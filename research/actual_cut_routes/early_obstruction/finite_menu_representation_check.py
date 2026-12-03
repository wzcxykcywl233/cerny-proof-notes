"""Replay a finite safe menu with two correlated nonabelian point actions."""

from itertools import product


def compose(first, second):
    return tuple(second[x] for x in first)


def group(generators):
    identity = tuple(range(6))
    seen = {identity}
    queue = [identity]
    for value in queue:
        for letter in generators:
            new = compose(value, letter)
            if new not in seen:
                seen.add(new)
                queue.append(new)
    return seen


def raw_table(cap):
    colors = 6
    size = colors * (cap + 1)
    actions = {name: [] for name in 'acsv+-'}
    for q in range(size):
        phase, color = divmod(q, colors)
        if phase == cap:
            advance = colors * cap
        else:
            after = (1 - color if color < 2 else color) if phase == cap - 1 else color
            advance = colors * (phase + 1) + after
        actions['a'].append(advance)
        actions['v'].append(color)
        offset, slot = divmod(color, 3)
        actions['c'].append(3 * offset + (slot + 1) % 3)
        actions['s'].append(3 * offset + (1 - slot if slot < 2 else slot))
        actions['+'].append(0 if color == 3 else color)
        actions['-'].append(3 if color == 0 else color)
    return actions


def follow(actions, word):
    row = tuple(range(6))
    for char in word:
        row = compose(row, actions[char])
    return row


def valid_menus(actions, cap):
    by_length = [{tuple(range(6))}]
    for length in range(1, cap + 1):
        row_set = {follow(actions, word + ('v',)) for word in product('acs', repeat=length)}
        assert all(len(set(row)) == 6 for row in row_set)
        by_length.append(row_set)
    return by_length


def fixed_operators(subgroup):
    # Character of the first standard S3 module against one copy each of
    # the trivial and the two independent standard modules.
    total = 0
    for perm in subgroup:
        first = sum(perm[i] == i for i in range(3)) - 1
        second = sum(perm[i] == i for i in range(3, 6)) - 1
        total += first * (1 + first + second)
    assert total % len(subgroup) == 0
    return total // len(subgroup)


def audit(cap):
    actions = raw_table(cap)
    assert len(set(follow(actions, 'a' * (cap + 1) + 'v'))) == 1
    menus = valid_menus(actions, cap)
    options = set()
    fixed = []
    target = {0, 3}
    for k, shell in enumerate(menus):
        options.update(shell)
        current = group(options)
        if k == 0:
            assert len(current) == 1
        elif k < cap:
            assert len(current) == 6
        else:
            assert len(current) == 36
        observations = {int(row[0] in target) - int(row[3] in target) for row in current}
        if k < cap:
            assert observations == {0}
        else:
            assert 1 in observations
        fixed.append(fixed_operators(current))
    assert fixed[1:cap] == [2] * (cap - 1) and fixed[-1] == 1
    surcharge = sum(d - 1 for d in fixed[1:cap])
    word = '-' + 'a' * cap + 'v'
    full = follow(actions, word)
    assert sum(x in target for x in full) == len(target) + 1
    assert surcharge == cap - 1
    return cap, len(actions['v']), surcharge, word


if __name__ == '__main__':
    for cap in range(2, 8):
        print(*audit(cap))
