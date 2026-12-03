"""Generate explicit raw tables, run the builder, independently replay every word."""
import argparse
from collections import deque
import json
from pathlib import Path

from paid_route import Constructor, Table


def paired_chain(r, e):
    if r < 4 or r % 2 or e < 2:
        raise ValueError('requires even r >= 4 and e >= 2')
    n = r + e
    f = [x if x < r else 0 for x in range(n)]
    p = [(x + 1) % r for x in f]
    a = list(range(n))
    a[0] = r
    for x in range(r, n - 1):
        a[x] = x + 1
    a[-1] = 0
    b, c = f[:], f[:]
    b[-2] = r // 2   # first contraction is within a block of two
    c[-1] = 1        # first contraction on the block quotient
    return {'entry': 'f', 'letters': {'f': f, 'p': p, 'a': a, 'b': b, 'c': c}}


def block_portal(k, chain_length):
    # Blocks are {i,i+k}. Four shallow copies implement an exact full
    # block transposition. The last two chain positions give the two roots.
    if k < 3 or chain_length < 3:
        raise ValueError('requires k >= 3 and chain length >= 3')
    r = 2 * k
    marked = [0, 1, 2, 3]
    n = r + 4 + chain_length
    start = r + 4
    f = list(range(r)) + marked + [0] * chain_length
    def shift(x):
        block, index = divmod(x, 2)
        return 2 * ((block + 1) % k) + (index ^ (block + 1 == k))
    p = [shift(i) for i in f]
    load = [(r + marked.index(i)) if i in marked else i for i in f]
    cross = f[:]
    for j in range(4):
        cross[r + j] = marked[(j + 2) % 4]
    a = [start if i == 0 else i for i in f]
    for x in range(start, n - 1):
        a[x] = x + 1
    a[-1] = 0
    early, late = f[:], f[:]
    early[-1] = 1
    late[-1] = 2
    return {'entry': 'f', 'letters': {'f': f, 'p': p, 'load': load, 'cross': cross,
                                        'a': a, 'b': early, 'c': late}}


def balanced_split_table(k=3):
    r = 2 * k
    f = list(range(r)) + [0, 0, 2, 0, 2]
    first, pre0, pre2, gate0, gate2 = range(r, r + 5)
    def rotate(i):
        group, side = divmod(i, 2)
        return 2 * ((group + 1) % k) + (side ^ (group + 1 == k))
    p = [rotate(i) for i in f]
    one = [first if i == 0 else i for i in f]
    collapse = f[:]
    collapse[first] = 1
    load_pair = [pre0 if i == 0 else pre2 if i == 2 else i for i in f]
    step = f[:]
    step[pre0], step[pre2] = gate0, gate2
    cross = f[:]
    cross[gate0], cross[gate2] = 2, 0
    return {'entry': 'f', 'letters': {'f': f, 'p': p, 'one': one, 'collapse': collapse,
                                       'load': load_pair, 'step': step, 'cross': cross}}


def independent(table, report):
    rows = table['letters']
    f = rows[table['entry']]
    representatives = sorted(set(f))
    def trace(starts, word):
        states = list(starts)
        for label, repeats in word:
            assert label in rows and type(repeats) is int and repeats > 0
            for _ in range(repeats):
                states = [rows[label][q] for q in states]
        return states
    # Recompute the raw entry, every reset segment, and each backward gain
    # from the input transition numbers alone; the builder's cone is unused.
    target = {report['final_state']}
    if target.issubset(representatives):
        gains = []
        for seg in reversed(report['forward_segments']):
            reached = trace(representatives, seg)
            previous = target
            target = {q for q, y in zip(representatives, reached) if y in previous}
            assert len(target) > len(previous)
            gains.append((len(previous), len(target)))
        assert list(map(tuple, report['backward_growth'])) == gains
        assert target == set(representatives)
    all_states = range(len(f))
    reached = trace(all_states, [[table['entry'], 1]])
    remaining = set(reached)
    for seg in report['forward_segments']:
        remaining = set(trace(remaining, seg))
    assert remaining == {report['final_state']}
    assert sum(n for _, n in report['word']) == report['word_length']
    # The packed complete word must match the independently reconstructed
    # blocks exactly, not just happen to reset the same table.
    reconstructed = [[table['entry'], 1]]
    for seg in report['forward_segments']:
        for c, count in seg:
            if reconstructed[-1][0] == c:
                reconstructed[-1][1] += count
            else:
                reconstructed.append([c, count])
    assert reconstructed == report['word']


def exact_small(data):
    rows = tuple(data['letters'].values())
    start = tuple(range(len(rows[0])))
    todo = deque([(start, 0)])
    seen = {start}
    while todo:
        states, depth = todo.popleft()
        if len(states) == 1:
            return depth
        for row in rows:
            new = tuple(sorted({row[q] for q in states}))
            if new not in seen:
                seen.add(new)
                todo.append((new, depth + 1))
    raise AssertionError('example failed to synchronize')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    parser.add_argument('--large', action='store_true')
    args = parser.parse_args()
    jobs = [('paired_chain_small', paired_chain(6, 6)),
            ('paired_chain_in_range', paired_chain(8, 51)),
            ('active_block_portal', block_portal(3, 9)),
            ('balanced_split', balanced_split_table())]
    if args.large:
        jobs.append(('active_portal_in_range', block_portal(3, 61500)))
    if args.output:
        args.output.mkdir(parents=True, exist_ok=True)
    for name, data in jobs:
        constructor = Constructor(Table(data))
        report = constructor.run(use_coarse=True)
        independent(data, report)
        summary = {'name': name, 'N': report['states'], 'r': report['rank'],
                   'd': report['first_middle'], 'eta': report['slack'],
                   'length': report['word_length'],
                   'layers': [(x['input_blocks'], x['output_blocks'], x['witness_kind'])
                              for x in report['layers']]}
        if summary['N'] <= 20:
            summary['shortest'] = exact_small(data)
        print(json.dumps(summary), flush=True)
        if args.output:
            output = args.output / (name + '.json')
            output.write_text(json.dumps({'summary': summary, 'certificate': report}, indent=2) + '\n')


if __name__ == '__main__':
    main()
