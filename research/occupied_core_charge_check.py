"""Replay the physical core-collection charges. All cost units are raw letters."""
from collections import deque


def instance(s):
    t, m = 2 * s**3, 2 * s**2 + 1
    r = t + m - 1
    section = [0, *range(t, r)]
    outside = section[1:]
    ident = list(range(r))
    rotation = ident[:]
    for i, x in enumerate(section):
        rotation[x] = section[(i + 1) % m]
    # All these control letters keep the core closed and rotate the external
    # states. This rotation, fixing 0 on the section, is outside <rotation>.
    rows = {"a": rotation}
    for i in range(t):
        row = ident[:]
        row[i] = (i + 1) % t
        for h, o in enumerate(outside):
            row[o] = outside[(h + 1) % len(outside)]
        rows[i] = row
    # Add the protected pair swaps so the raw family meets the two-block-size
    # hypothesis. A step towards the next block can protect any other block.
    for i in range(0, t, 2):
        row = ident[:]
        row[i], row[i + 1] = row[i + 1], row[i]
        rows[("swap", i)] = row
    gate = ident[:]
    for i in range(s):
        gate[section[i]] = (2 * i + 1) % t
    rows["gate"] = gate

    def step(states, letter):
        return {rows[letter][z] for z in states}

    def run(states, word):
        for letter in word:
            states = step(states, letter)
        return states

    def collect(states):
        core = sorted(z for z in states if z < t)
        if not core:
            return states, [], 0
        # Move a core particle forward into the next, then send the final
        # core particle to 0. Images of all exterior particles are replayed.
        word = list(range(core[0], core[-1]))
        location = core[-1]
        if location:
            word.extend(range(location, t))
        return run(states, word), word, len(core) - 1

    states, entrance, _ = collect(set(range(r)))
    assert states == set(section) and len(entrance) <= t * (t - 1)
    prefix = list(entrance)
    stages = []
    cutoff = m // s
    f = set(section[:s])
    while len(states) > cutoff:
        start = len(states)
        for offset in range(m):
            if len(states & f) > 1:
                break
            states = step(states, "a")
            prefix.append("a")
        else:
            raise AssertionError("the averaged fibre did not meet the image twice")
        states = step(states, "gate")
        prefix.append("gate")
        states, word, meetings = collect(states)
        prefix.extend(word)
        drop = start - len(states)
        assert states <= set(section) and 1 <= drop and meetings <= drop
        assert len(word) <= (meetings + 1) * (t - 1)
        stages.append((meetings, drop))
    assert sum(a for a, b in stages) <= m - len(states)
    assert run(set(range(r)), prefix) == states

    # On these test tables the nontrivial outside rotation is itself one raw
    # row on V (a core edge away from 0). Together with section rotation the
    # two give a transitive action on pairs. Align until the word resets Q.
    def tail_alignment(points):
        start = tuple(sorted(points)[:2])
        queue = deque([start])
        parent = {start: None}
        while queue:
            p = queue.popleft()
            if set(p) <= f:
                word = []
                while parent[p] is not None:
                    p, letter = parent[p]
                    word.append(letter)
                return word[::-1]
            for letter in ("a", 1):
                target = tuple(sorted(step(p, letter)))
                if target not in parent:
                    parent[target] = (p, letter)
                    queue.append(target)
        raise AssertionError("the test pair could not be aligned")

    complete = list(prefix)
    while len(states) > 1:
        start = len(states)
        moves = tail_alignment(states) + ["gate"]
        states, word, _ = collect(run(states, moves))
        complete.extend(moves + word)
        assert len(states) < start
    assert len(run(set(range(r)), complete)) == 1
    return r, len(prefix), len(complete), stages


if __name__ == "__main__":
    for parameter in (2, 3, 4, 6):
        print(instance(parameter))
