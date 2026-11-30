"""Independent exact checks of the binary-pattern stopping formula (standard library)."""

from fractions import Fraction
from itertools import product


def solve(matrix, rhs):
    """Solve a nonsingular integer system by rational Gaussian elimination."""
    rows = [list(map(Fraction, row + [b])) for row, b in zip(matrix, rhs)]
    n = len(rows)
    for j in range(n):
        i = next(i for i in range(j, n) if rows[i][j])
        rows[i], rows[j] = rows[j], rows[i]
        for i in range(j + 1, n):
            if rows[i][j]:
                ratio = rows[i][j] / rows[j][j]
                for c in range(j, n + 1):
                    rows[i][c] -= ratio * rows[j][c]
    result = [Fraction(0)] * n
    for j in reversed(range(n)):
        tail = sum(rows[j][c] * result[c] for c in range(j + 1, n))
        result[j] = (rows[j][-1] - tail) / rows[j][j]
    return result


def border_data(word, h):
    """KMP border chain, binary prefix residues and inverse powers of 2."""
    n = len(word)
    failure = [0] * n
    for i in range(1, n):
        j = failure[i - 1]
        while j and word[i] != word[j]:
            j = failure[j - 1]
        failure[i] = j + (word[i] == word[j])
    prefix = [0]
    inverse = [1]
    half = (h + 1) // 2
    for bit in word:
        prefix.append((2 * prefix[-1] + int(bit)) % h)
        inverse.append((half * inverse[-1]) % h)
    b = n
    while b:
        yield b, prefix[b], inverse[b]
        b = failure[b - 1]


def border_matrix(word, h):
    d = [[int(i == j) for j in range(h)] for i in range(h)]
    for b, prefix, inv in border_data(word, h):
        for r in range(h):
            t = (inv * (r - prefix)) % h
            d[r][t] += 1 << b
            d[r][(2 * t) % h] -= 1 << (b - 1)
            d[r][(2 * t + 1) % h] -= 1 << (b - 1)
    return d


def by_borders(word, k):
    h = k
    v = 0
    while h % 2 == 0:
        h //= 2
        v += 1
    if any(bit == '1' for bit in word[max(0, len(word) - v):]):
        return Fraction(0)
    if v > len(word):
        return Fraction(1, 1 << len(word))
    if h == 1:
        return Fraction(1)
    d = border_matrix(word, h)
    return solve(d, [1] + [0] * (h - 1))[0]


def by_markov_chain(word, k):
    """First-step conditional probabilities on (matched prefix length, residue)."""
    m = len(word)
    n = m * k
    a = [[0] * n for _ in range(n)]
    rhs = [0] * n
    for matched in range(m):
        for r in range(k):
            i = matched * k + r
            a[i][i] = 2
            for bit in '01':
                appended = word[:matched] + bit
                new_match = max(j for j in range(m + 1) if appended.endswith(word[:j]))
                new_r = (2 * r + int(bit)) % k
                if new_match == m:
                    rhs[i] += int(new_r == 0)
                else:
                    a[i][new_match * k + new_r] -= 1
    return solve(a, rhs)[0]


def main():
    assert border_matrix('11', 3) == [[2, 0, -1], [-1, 4, -2], [0, -3, 4]]
    assert by_borders('11', 3) == by_markov_chain('11', 3) == Fraction(10, 17)
    cases = 0
    for length in range(1, 5):
        for bits in product('01', repeat=length):
            word = ''.join(bits)
            for k in range(1, 11):
                result = by_borders(word, k)
                reference = by_markov_chain(word, k)
                assert result == reference, (word, k, result, reference)
                cases += 1
    print(f'11 modulo 3 gives 10/17. All {cases} independent Markov comparisons passed.')


if __name__ == '__main__':
    main()
