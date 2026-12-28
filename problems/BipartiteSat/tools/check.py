"""Check ordinary unordered K_{2,t} saturation. Input rows are bit masks."""
from itertools import combinations


def published_family(n, t):
    """Moshkovitz–Shapira template with a cyclic regular block."""
    small = (t - 2) // 2
    m = n - 1 - small
    if t < 3 or m < t - 2:
        raise ValueError("require t >= 3 and n-1-floor((t-2)/2) >= t-2")
    rows = [(1 << n) - 1] + [(1 << (small + 1)) - 1] * small
    for i in range(m):
        rows.append(1 | sum(1 << (1 + small + (i+j) % m) for j in range(t-2)))
    return tuple(rows)


def check(rows, t):
    """Return (success, diagnostic), allowing either orientation of a new copy."""
    n = len(rows)
    if t < 2 or any(not 0 <= row < (1 << n) for row in rows):
        raise ValueError("invalid row mask or t")
    columns = [sum(((r >> j) & 1) << i for i, r in enumerate(rows)) for j in range(n)]
    close = []
    for label, side in (("left", rows), ("right", columns)):
        witness = [0] * n
        for i, j in combinations(range(n), 2):
            common = (side[i] & side[j]).bit_count()
            if common >= t:
                return False, ("existing copy", label, i, j)
            if common == t - 1:
                witness[i] |= side[j]
                witness[j] |= side[i]
        close.append(witness)
    for i, row in enumerate(rows):
        for j in range(n):
            if ((row | close[0][i]) >> j) & 1 or (close[1][j] >> i) & 1:
                continue
            return False, ("uncovered nonedge", i, j)
    return True, sum(r.bit_count() for r in rows)


def by_definition(rows, t):
    """Directly insert each missing edge and test every required rectangle."""
    n = len(rows)
    def contains(matrix):
        for a, b in ((2, t), (t, 2)):
            for left in combinations(range(n), a):
                for right in combinations(range(n), b):
                    if all((matrix[i] >> j) & 1 for i in left for j in right):
                        return True
        return False
    if contains(rows):
        return False
    for i, row in enumerate(rows):
        for j in range(n):
            if not (row >> j) & 1:
                new = rows[:i] + (row | (1 << j),) + rows[i+1:]
                if not contains(new):
                    return False
    return True


def main():
    for bits in range(1 << 9):
        rows = tuple((bits >> (3*i)) & 7 for i in range(3))
        assert check(rows, 3)[0] == by_definition(rows, 3)
    print("All 512 three-by-three matrices, t=3: both checkers agree.")
    tested = 0
    for t in range(3, 11):
        first = max(t, 1 + (t-2)//2 + t-2)
        for n in range(first, first + 24):
            rows = published_family(n, t)
            assert check(rows, t) == (True, t*n - (t*t)//4)
            tested += 1
    print(f"Published template: {tested} admissible (n,t) pairs checked.")
    rows = published_family(7, 5)
    assert check(rows, 5) == (True, 29) and by_definition(rows, 5)
    removed = (rows[0] ^ 1,) + rows[1:]
    added = (rows[0], rows[1] | (1 << 2)) + rows[2:]
    assert check(removed, 5)[1][0] == "uncovered nonedge"
    assert check(added, 5)[1][0] == "existing copy"
    print("n=7, t=5: 29 edges. Deletion and addition controls both rejected.")
    print("This checks constructions, not optimality or the conjectured lower bound.")


if __name__ == "__main__":
    main()
