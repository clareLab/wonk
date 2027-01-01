import sys


def mul(a, b, deg):
    out = [0] * (deg + 1)
    for i, x in enumerate(a):
        if x == 0 or i > deg:
            continue
        for j, y in enumerate(b):
            if i + j > deg:
                break
            out[i + j] += x * y
    return out


def stretch(a, k, deg):
    out = [0] * (deg + 1)
    for i, x in enumerate(a):
        if i * k > deg:
            break
        out[i * k] = x
    return out


def add(deg, *terms):
    out = [0] * (deg + 1)
    for coeff, poly in terms:
        for i in range(min(deg, len(poly) - 1) + 1):
            out[i] += coeff * poly[i]
    return out


def count(n):
    r = [1] + [0] * n
    for k in range(1, n + 1):
        d = k - 1
        r2, r3 = stretch(r, 2, d), stretch(r, 3, d)
        z3 = add(d, (1, mul(mul(r, r, d), r, d)), (3, mul(r, r2, d)), (2, r3))
        assert z3[d] % 6 == 0
        r[k] = z3[d] // 6

    d = n
    r2, r3, r4 = stretch(r, 2, d), stretch(r, 3, d), stretch(r, 4, d)
    rr = mul(r, r, d)
    z4 = add(
        d,
        (1, mul(rr, rr, d)),
        (6, mul(rr, r2, d)),
        (3, mul(r2, r2, d)),
        (8, mul(r, r3, d)),
        (6, r4),
    )
    assert all(c % 24 == 0 for c in z4)
    vertex_rooted = [0] + [c // 24 for c in z4[:d]]

    s = r[:]
    s[0] -= 1
    s2 = r2[:]
    s2[0] -= 1
    q = add(d, (1, mul(s, s, d)), (1, s2))
    assert all(c % 2 == 0 for c in q)
    edge_rooted = [c // 2 for c in q]

    return vertex_rooted[n] - edge_rooted[n] + s2[n]


if __name__ == "__main__":
    print(count(int(sys.argv[1])))
