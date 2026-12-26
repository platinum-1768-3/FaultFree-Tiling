import sys

def row_fills(profile, a, b, q):
    """Enumerate ways to fill the zero cells of `profile` (tuple of remaining heights) in one row.
    Returns list of (new_profile_after_row, crossed_mask, placements)."""
    res = []
    cur = list(profile)
    def rec(x, mask, plc):
        while x < q and cur[x] > 0:
            x += 1
        if x == q:
            res.append((tuple(cur), mask, tuple(plc)))
            return
        for (w, h) in ((a, b), (b, a)) if a != b else ((a, b),):
            if x + w <= q and all(cur[t] == 0 for t in range(x, x + w)):
                for t in range(x, x + w): cur[t] = h
                m = mask
                for k in range(x + 1, x + w): m |= 1 << k
                plc.append((x, w, h))
                rec(x + w, m, plc)
                plc.pop()
                for t in range(x, x + w): cur[t] = 0
    rec(0, 0, [])
    return res

def exists_ff(a, b, p, q):
    """fault-free tiling of p rows x q cols with a x b bricks (both orientations). Returns bool."""
    full = (1 << q) - 2  # lines 1..q-1
    # state after finishing a row: profile of remaining heights below (after decrement)
    states = {tuple([0] * q): [0]}  # profile -> list of maximal masks of crossed vertical lines
    cache = {}
    for i in range(p):
        new = {}
        for prof, masks in states.items():
            if i > 0 and all(v == 0 for v in prof):
                continue  # horizontal fault at line i
            if prof not in cache:
                cache[prof] = row_fills(prof, a, b, q)
            for (np_, m, plc) in cache[prof]:
                # crossing by continuing bricks was already recorded when placed
                nprof = tuple(v - 1 for v in np_)
                if p - i - 1 < max(nprof): continue
                lst = new.setdefault(nprof, [])
                for m0 in masks:
                    mm = m0 | m
                    if any((mm | o) == o for o in lst): continue
                    lst[:] = [o for o in lst if (o | mm) != mm]
                    lst.append(mm)
        states = new
        if not states: return False
    return full in states.get(tuple([0] * q), [])

def nreps_pos(a, b, n):
    return sum(1 for x in range(1, n // a + 1) if (n - a * x) > 0 and (n - a * x) % b == 0)

def graham(a, b, p, q):
    if p * q == a * b and ((p, q) == (a, b) or (p, q) == (b, a)): return 'trivial'
    c1 = all((p % t == 0 or q % t == 0) for t in (a, b))
    c2 = nreps_pos(a, b, p) >= 2 and nreps_pos(a, b, q) >= 2
    c3 = not ({a, b} == {1, 2} and p == 6 and q == 6)
    return c1 and c2 and c3

if __name__ == '__main__':
    sys.stdout.reconfigure(encoding='utf-8'); sys.stderr.reconfigure(encoding='utf-8')   # 表示は、端末の文字コードによらず UTF-8 にする
    if len(sys.argv) != 5: sys.exit('使い方: python3 crosscheck.py a b P Q  (行数 <= 列数 の盤面だけを調べる)')
    a, b, P, Q = map(int, sys.argv[1:5])
    bad = 0
    for p in range(1, P + 1):
        for q in range(p, Q + 1):
            g = graham(a, b, p, q)
            e = exists_ff(a, b, p, q)
            if g == 'trivial':
                tag = 'trivial(1 brick)' + (' ff' if e else ' NOT ff?')
                print(a, b, p, q, tag)
                if not e:       # ブロック一枚の盤面は、かならず切れ目のない敷き詰めである。見つからなければ総当たりの誤り
                    bad += 1
                    print('MISMATCH', a, b, p, q, 'single brick not found by the search')
                continue
            if bool(g) != bool(e):
                bad += 1
                print('MISMATCH', a, b, p, q, 'graham', g, 'exists', e)
            elif e:
                print(a, b, p, q, 'exists')
    print('mismatches', bad)
    # 1x1 は定理の仮定 (a と b は異なる) の外で、両辺が 3 以上の盤面のすべてで食い違うのが正しい
    expected = sum(1 for p in range(3, P + 1) for q in range(p, Q + 1)) if a == b == 1 else 0
    sys.exit(0 if bad == expected else 1)
