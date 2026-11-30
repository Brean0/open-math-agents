"""Exhaustive labelled subdivisions for MathOverflow 301586. Python 3.10+."""

from itertools import combinations, product


def core_cycles(edges):
    """List all simple cycles once, recording edge indices and oriented vertices."""
    neighbors = [set() for _ in range(1 + max(max(edge) for edge in edges))]
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    edge_index = {frozenset(edge): i for i, edge in enumerate(edges)}
    records = []
    for start in range(len(neighbors)):
        stack = [(start,)]
        while stack:
            path = stack.pop()
            tail = path[-1]
            for v in neighbors[tail]:
                if v == start and len(path) >= 3 and path[1] < tail:
                    pairs = tuple(zip(path, path[1:] + (start,)))
                    indices = tuple(edge_index[frozenset(pair)] for pair in pairs)
                    vertex_set = set(path)
                    chords = tuple(i for i, (a, b) in enumerate(edges)
                                   if a in vertex_set and b in vertex_set and i not in indices)
                    records.append((pairs, indices, chords))
                elif v > start and v not in path:
                    stack.append(path + (v,))
    return records


def subdivide(edges, lengths):
    order = 1 + max(max(edge) for edge in edges)
    neighbors = [set() for _ in range(order + sum(lengths) - len(edges))]
    interiors = {}
    for (a, b), length in zip(edges, lengths):
        middle = tuple(range(order, order + length - 1))
        order += length - 1
        interiors[a, b] = middle
        interiors[b, a] = middle[::-1]
        vertices = (a,) + middle + (b,)
        for u, v in zip(vertices, vertices[1:]):
            neighbors[u].add(v)
            neighbors[v].add(u)
    return neighbors, interiors


def survives_closed_star_deletions(neighbors):
    vertices = set(range(len(neighbors)))
    for u, adjacent in enumerate(neighbors):
        unseen = vertices.difference(adjacent, {u})
        if unseen:
            stack = [unseen.pop()]
            while stack:
                new = unseen.intersection(neighbors[stack.pop()])
                unseen.difference_update(new)
                stack.extend(new)
            if unseen:
                return False
    return True


def overlap_connected(cycles):
    parents = list(range(len(cycles)))

    def root(i):
        while i != parents[i]:
            parents[i] = parents[parents[i]]
            i = parents[i]
        return i

    first_cycle = {}
    for i, cycle in enumerate(cycles):
        wrapped = cycle + cycle[:3]
        for j in range(len(cycle)):
            arc = wrapped[j:j + 4]
            arc = min(arc, arc[::-1])
            earlier = first_cycle.setdefault(arc, i)
            parents[root(i)] = root(earlier)
    return len({root(i) for i in range(len(cycles))}) <= 1


def check(name, edges, max_length):
    core = core_cycles(edges)
    tested = girth_ok = stars_ok = failures = 0
    for lengths in product(range(1, max_length + 1), repeat=len(edges)):
        tested += 1
        if any(sum(lengths[i] for i in indices) < 5 for _, indices, _ in core):
            continue
        girth_ok += 1
        neighbors, interiors = subdivide(edges, lengths)
        if not survives_closed_star_deletions(neighbors):
            continue
        stars_ok += 1
        cycles = []
        for pairs, _, chords in core:
            if any(lengths[i] == 1 for i in chords):
                continue
            cycles.append(tuple(v for a, b in pairs for v in (a,) + interiors[a, b]))
        if not overlap_connected(cycles):
            failures += 1
            print("Counterexample", name, lengths)
    print(f"{name:18s} {tested:8d} {girth_ok:8d} {stars_ok:8d} {failures:8d}", flush=True)
    return tested, girth_ok, stars_ok, failures


if __name__ == "__main__":
    cube = [(u, u ^ (1 << k)) for u in range(8) for k in range(3) if not u & (1 << k)]
    prism = [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)]
    families = [
        ("Cube", cube, 2),
        ("K4", list(combinations(range(4), 2)), 3),
        ("K3,3", list(product(range(3), range(3, 6))), 3),
        ("K5", list(combinations(range(5), 2)), 2),
        ("Triangular prism", prism, 3),
        ("K2,3", list(product(range(2), range(2, 5))), 3),
    ]
    print("Core                  Total    Girth    Stars   Failed")
    results = [check(*family) for family in families]
    totals = tuple(map(sum, zip(*results)))
    print("Total", *totals)
    assert totals[1:] == (35910, 30032, 0)
