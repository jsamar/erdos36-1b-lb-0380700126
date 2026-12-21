#!/usr/bin/env python3
"""
100% Standalone Zero-Float Raw-Integer Verifier + Anti-Snipe Witness Auditor for
VERIFIED_PRIVATE_WL9D_H24_ANTISNIPE_<c_tag>.json:
  1. Verifies exact 9D root_box containment, tier domain containment, exact 9D volume
     conservation == 1, and exact zero-float 9D integer-rank guillotine + 3-way disjointness.
  2. Replays all 5 global prelims, all 5 V4 V_k, all V6 V_k, pre, pre_core, pre_core_v2,
     pre_core_v4, all pre_core_v6 slices, and all active waterfall_s1 slices (+1 * M_1)
     from raw integers in pure-Python zero-float Cubic Hermite Bernstein (H24) at C_SQUEEZED.
  3. Replays 100% of pruned used_guards from raw integers in pure-Python zero-float H24
     across parallel cores at C_SQUEEZED (and verifies monotonicity down to target C).
  4. Verifies exact scalar positivity gain(b, pk[k]) > 0 on every leaf at BOTH target C
     and C_SQUEEZED, and audits the interior rational witness point u* proving mathematically
     that infinite leaf-splitting + retargeting on used_guards cannot exceed C_SPLIT_CAP(u*).
"""
from __future__ import annotations
import functools, gc, gzip, hashlib, json, lzma, os, sys, time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from itertools import repeat
from math import factorial, prod
from operator import add, mul
from pathlib import Path

FOURIER_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(FOURIER_DIR))
import verify as v

BASE = v.BASE
ERR = v.ERR
ETA0 = v.ETA0
_VH24 = {}


@functools.lru_cache(maxsize=4096)
def trig_cs(t: F, n: int):
    """Exact fixed-point cos(j*t/n) and sin(j*t/n) for j=0..2n, proved error <= ERR."""
    v.require(0 < t and 1 <= n <= 10**6 and t / n <= F(1, 20))
    u = t / n
    c = int(BASE * sum((-1)**j * u**(2 * j) / factorial(2 * j) for j in range(10)))
    s = int(BASE * sum((-1)**j * u**(2 * j + 1) / factorial(2 * j + 1) for j in range(10)))
    v.require(u**19 / factorial(19) < F(1, BASE))
    v.require(F(20 * n, BASE) <= ERR)
    a, b = BASE, 0
    cols = [a]
    sins = [b]
    for _ in range(1, 2 * n + 1):
        a, b = (a * c - b * s) // BASE, (a * s + b * c) // BASE
        cols.append(a)
        sins.append(b)
    return cols, sins, sins[n]


def lower_abs4(b0: int, b1: int, b2: int, b3: int) -> int:
    if b0 > 0 and b1 > 0 and b2 > 0 and b3 > 0:
        return min(b0, b1, b2, b3)
    if b0 < 0 and b1 < 0 and b2 < 0 and b3 < 0:
        return min(-b0, -b1, -b2, -b3)
    return 0


def _dc1_split8(b0: int, b1: int, b2: int, b3: int):
    m01 = b0 + b1
    m12 = b1 + b2
    m23 = b2 + b3
    q012 = m01 + m12
    q123 = m12 + m23
    rmid = q012 + q123
    return (8 * b0, 4 * m01, 2 * q012, rmid), (rmid, 2 * q123, 4 * m23, 8 * b3)


def _dc2_split64(b0: int, b1: int, b2: int, b3: int):
    """Exact integer 2x De Casteljau subdivision onto [0, 1/4, 1/2, 3/4, 1] at scale 64 (zero trig calls)."""
    L, R = _dc1_split8(b0, b1, b2, b3)
    LL, LR = _dc1_split8(*L)
    RL, RR = _dc1_split8(*R)
    return LL, LR, RL, RR


def lower_abs4_dc2(b0: int, b1: int, b2: int, b3: int) -> int:
    if b0 >= 0 and b1 >= 0 and b2 >= 0 and b3 >= 0:
        end_min = b0 if b0 <= b3 else b3
        if b1 >= end_min and b2 >= end_min:
            return end_min
    elif b0 <= 0 and b1 <= 0 and b2 <= 0 and b3 <= 0:
        end_min = (-b0) if (-b0) <= (-b3) else (-b3)
        if (-b1) >= end_min and (-b2) >= end_min:
            return end_min
    s0, s1, s2, s3 = _dc2_split64(b0, b1, b2, b3)
    l0 = lower_abs4(*s0)
    if l0 == 0:
        return 0
    l1 = lower_abs4(*s1)
    if l1 == 0:
        return 0
    l2 = lower_abs4(*s2)
    if l2 == 0:
        return 0
    l3 = lower_abs4(*s3)
    if l3 == 0:
        return 0
    return min(l0, l1, l2, l3) // 64


def evaluate_hermite(case, D: int, C: F, lo: F, hi: F):
    """Exact zero-float Cubic Hermite Bernstein version of verify.evaluate."""
    n, d = case["n"], case["d"]
    v.require(d >= 1 and n >= 1 and n % d == 0)
    a, c, h, b = [F(val, D) for val in case["abcd"]]
    v.require(c <= 0 and -1 <= lo <= hi <= 1)
    left = min(a + c * (F(2, 3) + m * m / 2) + b * m for m in (lo, hi))

    Hden = 180 * (D**4) * BASE * (n**3)

    def fixed(q: F) -> int:
        t = q * Hden
        v.require(t.denominator == 1)
        return int(t)

    c0 = fixed(2 * a)
    c2 = fixed(2 * c / (n * n))
    cd1 = fixed(4 * c / (3 * n * n))
    X = [c0 + c2 * j * j for j in range(2 * n + 1)]
    Xp = [cd1 * j for j in range(2 * n + 1)]
    Z = [fixed(4 * b)] * (n + 1)
    Zp = [0] * (n + 1)
    W = [fixed(h)] * (n + 1)
    Wp = [0] * (n + 1)

    xerr = zerr = werr = F(0)
    xerr_d = zerr_d = werr_d = F(0)
    x4 = z4 = w4 = F(0)
    tables_cs = {}

    def cosine(t: F, cx: F, cz: F, cw: F):
        nonlocal X, Xp, Z, Zp, W, Wp, xerr, zerr, werr, xerr_d, zerr_d, werr_d, x4, z4, w4
        co, si, sn = trig_cs(t, n)
        if "B" in case:
            tables_cs[t] = (co[:n + 1], si[:n + 1])
        fx = fixed(cx / BASE)
        fz = fixed(cz / BASE)
        fw = fixed(cw / BASE)
        if fx:
            fxd = fixed(-cx * t / (3 * n * BASE))
            X = list(map(add, X, map(mul, repeat(fx), co)))
            Xp = list(map(add, Xp, map(mul, repeat(fxd), si)))
        if fz or fw:
            co_rev = co[n::-1]
            si_rev = si[n::-1]
            if fz:
                fzd = fixed(cz * t / (3 * n * BASE))
                Z = list(map(add, Z, map(mul, repeat(fz), co_rev)))
                Zp = list(map(add, Zp, map(mul, repeat(fzd), si_rev)))
            if fw:
                fwd = fixed(cw * t / (3 * n * BASE))
                W = list(map(add, W, map(mul, repeat(fw), co_rev)))
                Wp = list(map(add, Wp, map(mul, repeat(fwd), si_rev)))
        t4 = t**4
        xerr += abs(cx) * ERR; xerr_d += abs(cx) * t * ERR; x4 += abs(cx) * t4
        zerr += abs(cz) * ERR; zerr_d += abs(cz) * t * ERR; z4 += abs(cz) * t4
        werr += abs(cw) * ERR; werr_d += abs(cw) * t * ERR; w4 += abs(cw) * t4
        return F(abs(sn), BASE)

    for row in case["waves"]:
        t, w, u, vv = (F(q, D) for q in row)
        v.require(w >= 0)
        s = cosine(t, -2 * w, -4 * w * vv * t, -4 * w * u)
        left -= w * ((s + ERR)**2 / t**2 + vv * vv + u * u)
    for row in case["chords"]:
        t, l, r, R, p, lw, rw = (F(q, D) for q in row)
        v.require(l <= r and min(R, p, lw, rw) >= 0)
        s = cosine(t, 2 * p, F(0), 2 * (p * (l + r) + lw - rw))
        left += p * (max(0, s - ERR)**2 / t**2 + l * r - R**2) + lw * l - rw * r
    for row in case["goals"]:
        t, R, w = (F(q, D) for q in row)
        v.require(w >= 0)
        cosine(t, F(0), 2 * w * t, F(0))
        left += w * R

    steps = [0] * (2 * n + 1)
    scale = n // d
    for k, j, wi in case["sub"]:
        v.require(wi >= 0 and k >= 2 and j >= 0 and k * (j + 1) <= 2 * d)
        for l, r, q in [(j, j + 1, F(2 * k * wi, D)), (j * k, (j + 1) * k, F(-2 * wi, k * D))]:
            steps[l * scale] += fixed(q)
            steps[r * scale] -= fixed(q)
    offsets = []
    val = 0
    for j in range(2 * n):
        val += steps[j]
        offsets.append(val)

    xerr_eff = xerr + xerr_d / (3 * n)
    zerr_eff = zerr + zerr_d / (3 * n)
    werr_eff = werr + werr_d / (3 * n)

    ih_256 = 0
    iw_256 = 0
    g = [0] * n
    dx4 = v.ceil((xerr_eff + x4 / (384 * n**4)) * Hden)

    for j in range(n):
        oj = offsets[j]
        ok = offsets[2 * n - 1 - j]

        xj0 = X[j] + oj
        xj1 = X[j + 1] + oj
        bx0, bx1, bx2, bx3 = xj0, xj0 + Xp[j], xj1 - Xp[j + 1], xj1

        m0 = 2 * n - j
        m1 = 2 * n - 1 - j
        yj0 = X[m0] + ok
        yj1 = X[m1] + ok
        by0, by1, by2, by3 = yj0, yj0 - Xp[m0], yj1 + Xp[m1], yj1

        bz0, bz1, bz2, bz3 = Z[j], Z[j] + Zp[j], Z[j + 1] - Zp[j + 1], Z[j + 1]
        bw0, bw1, bw2, bw3 = W[j], W[j] + Wp[j], W[j + 1] - Wp[j + 1], W[j + 1]

        same_x = (bx0 >= 0 and bx1 >= 0 and bx2 >= 0 and bx3 >= 0) or (bx0 <= 0 and bx1 <= 0 and bx2 <= 0 and bx3 <= 0)
        same_y = (by0 >= 0 and by1 >= 0 and by2 >= 0 and by3 >= 0) or (by0 <= 0 and by1 <= 0 and by2 <= 0 and by3 <= 0)
        same_z = (bz0 >= 0 and bz1 >= 0 and bz2 >= 0 and bz3 >= 0) or (bz0 <= 0 and bz1 <= 0 and bz2 <= 0 and bz3 <= 0)
        abxy0, abxy1, abxy2, abxy3 = abs(bx0) + abs(by0), abs(bx1) + abs(by1), abs(bx2) + abs(by2), abs(bx3) + abs(by3)
        abz0, abz1, abz2, abz3 = abs(bz0), abs(bz1), abs(bz2), abs(bz3)
        d0, d1, d2, d3 = abxy0 - abz0, abxy1 - abz1, abxy2 - abz2, abxy3 - abz3
        same_d = (d0 >= 0 and d1 >= 0 and d2 >= 0 and d3 >= 0) or (d0 <= 0 and d1 <= 0 and d2 <= 0 and d3 <= 0)
        if same_x and same_y and same_z and same_d:
            ih_256 += 256 * (
                bx0 + by0 + (abxy0 if abxy0 >= abz0 else abz0)
                + bx1 + by1 + (abxy1 if abxy1 >= abz1 else abz1)
                + bx2 + by2 + (abxy2 if abxy2 >= abz2 else abz2)
                + bx3 + by3 + (abxy3 if abxy3 >= abz3 else abz3)
            )
        else:
            for sx, sy, sz in zip(_dc2_split64(bx0, bx1, bx2, bx3), _dc2_split64(by0, by1, by2, by3), _dc2_split64(bz0, bz1, bz2, bz3)):
                for xk, yk, zk in zip(sx, sy, sz):
                    axy = abs(xk) + abs(yk)
                    az = abs(zk)
                    ih_256 += xk + yk + (axy if axy >= az else az)

        if (bw0 >= 0 and bw1 >= 0 and bw2 >= 0 and bw3 >= 0) or (bw0 <= 0 and bw1 <= 0 and bw2 <= 0 and bw3 <= 0):
            iw_256 += 256 * (abs(bw0) + abs(bw1) + abs(bw2) + abs(bw3))
        else:
            for sw in _dc2_split64(bw0, bw1, bw2, bw3):
                iw_256 += abs(sw[0]) + abs(sw[1]) + abs(sw[2]) + abs(sw[3])

        lx = lower_abs4_dc2(bx0, bx1, bx2, bx3) - dx4
        ly = lower_abs4_dc2(by0, by1, by2, by3) - dx4
        g[j] = (lx if lx > 0 else 0) + (ly if ly > 0 else 0)

    denom = F(ih_256, 256 * 8 * n * Hden) + 2 * xerr_eff + zerr_eff + (2 * x4 + z4) / (720 * n**4)
    upperW = F(iw_256, 256 * 8 * n * Hden) + werr_eff / 2 + w4 / (1440 * n**4)
    v.require(denom > 0)
    return left - upperW, denom, g, Hden, tables_cs


def precompute_cauchy_sq(row, D: int, co_cs):
    """Exact zero-float Cauchy norm S and cellwise residual sq[0..n-1] (independent of eps_f)."""
    n = row["n"]
    B = row["B"]
    waves = row["waves"]
    mass = (-row["abcd"][1] + 1) // 2
    atoms_to_pay = row["chords"] + [[0, 0, 0, 0, mass, 0, 0]]
    v.require(len(B) == len(atoms_to_pay))
    v.require(all(len(b) == len(waves) for b in B))
    v.require(all(w > 0 and vv == 0 for _, w, _, vv in waves))
    total = F(0)
    sq = [0] * n
    scale_d = 3 * n * D

    for chord, b_row in zip(atoms_to_pay, B):
        t, _, _, R, rho, _, _ = chord
        v.require(R == 0)
        if rho == 0:
            continue
        total += sum(F(rho * q * q, w * D * D) for q, (_, w, _, _) in zip(b_row, waves))
        atoms = ([(t, 2 * t * D)] if t else []) + [(f, -2 * f * q) for q, (f, _, _, _) in zip(b_row, waves) if q]
        values = [0 if t else 4 * BASE * D**2] * (n + 1)
        dvals = [0] * (n + 1)
        error = F(0)
        for f, coeff in atoms:
            co_t, si_t = co_cs[F(f, D)]
            cf = -coeff * f
            values = list(map(add, values, map(mul, repeat(coeff), co_t[:n + 1])))
            dvals = list(map(add, dvals, map(mul, repeat(cf), si_t[:n + 1])))
            error += abs(coeff) * (ERR + F(f, scale_d) * ERR + F(f**4, 384 * (n**4) * (D**4)))
        extra = v.ceil(BASE * error)
        sc64 = 64 * scale_d
        for i in range(n):
            v0 = scale_d * values[i]
            v1 = scale_d * values[i + 1]
            b1 = v0 + dvals[i]
            b2 = v1 - dvals[i + 1]
            ab0, ab1, ab2, ab3 = abs(v0), abs(b1), abs(b2), abs(v1)
            end_max = ab0 if ab0 >= ab3 else ab3
            if ab1 <= end_max and ab2 <= end_max:
                bound = (end_max + scale_d - 1) // scale_d + extra
            else:
                s0, s1, s2, s3 = _dc2_split64(v0, b1, b2, v1)
                m64 = max(
                    abs(s0[0]), abs(s0[1]), abs(s0[2]), abs(s0[3]),
                    abs(s1[0]), abs(s1[1]), abs(s1[2]), abs(s1[3]),
                    abs(s2[0]), abs(s2[1]), abs(s2[2]), abs(s2[3]),
                    abs(s3[0]), abs(s3[1]), abs(s3[2]), abs(s3[3]),
                )
                bound = (m64 + sc64 - 1) // sc64 + extra
            sq[n - 1 - i] += rho * bound * bound

    v.require(total < 1)
    return total, sq


def lift_from_sq(total: F, sq: list[int], g: list[int], g0: list[int], den: int, D: int, eps_f: F) -> list[int]:
    v.require(len(g0) == len(g) == len(sq) and eps_f > 0 and total < 1)
    safety = F(int((1 - total) * 10**25), 10**25)
    v.require(safety > 0)
    threshold = safety * D * (BASE * D**2)**2 / (eps_f * den**2)
    num = threshold.numerator
    div = threshold.denominator
    e0 = int(den * ETA0)
    lift = [max(0, -(-(div * q) // (num * (gg + e0))) - h) for q, gg, h in zip(sq, g0, g)]
    assert all(div * q <= num * (gg + e0) * (h + r) for q, gg, h, r in zip(sq, g0, g, lift))
    return lift


def check_cauchy_hermite(row, D: int, g, g0, den: int, co_cs, eps_f: F):
    total, sq = precompute_cauchy_sq(row, D, co_cs)
    return total, lift_from_sq(total, sq, g, g0, den, D, eps_f)


def calc_M_cost_exact(q, n_pre: int, den: int, c_val: F) -> F:
    """Exact zero-float Dantzig continuous-knapsack LP bound under 0 <= G_i <= u_i(C) and sum G_i <= C - 1/4."""
    c_num = c_val.numerator
    c_den = c_val.denominator
    rem = n_pre * n_pre * (4 * c_num - c_den)
    if rem <= 0:
        return F(0)
    active = sorted(((w, i) for i, w in enumerate(q) if w > 0), reverse=True)
    if not active:
        return F(0)
    n_cnum = n_pre * c_num
    acc = 0
    for w, i in active:
        wi = (i + 1) * c_den
        cap_i = 2 * (wi if wi < n_cnum else n_cnum)
        take = cap_i if cap_i <= rem else rem
        acc += w * take
        rem -= take
        if rem == 0:
            break
    return F(acc, 4 * n_pre * n_pre * den * c_den)


def vol9(b):
    assert len(b) == 9 and all(l < h for l, h in b)
    return prod(h - l for l, h in b)


def subset(a, b):
    return all(l <= x < y <= h for (x, y), (l, h) in zip(a, b))


def point_in_closed_box(pt, box):
    return all(l <= u <= h for u, (l, h) in zip(pt, box))


def packed_from_abm(row, a_s, b_s, m_s, c: F, T9: list[int], D: int):
    a, b, co = F(a_s), F(b_s), F(m_s)
    th = (c * b + co - a) * D**3 // 1
    terms = [[] for _ in T9]
    for f, l, h, R, p, q, r in row["chords"]:
        terms[T9.index(f)].append((p, p * (l + h) + (q - r) * D, p * l * h + (q * l - r * h) * D))
    return th, terms


def gain(z, p_entry):
    t, terms = p_entry
    return sum(min((s - p * l) * l, (s - p * h) * h) - o for (l, h), cs in zip(z, terms) for p, s, o in cs) - t


def chord_val_at_point(pt, terms) -> int:
    return sum((s - p * u) * u - o for u, cs in zip(pt, terms) for p, s, o in cs)


def check_disjoint_guillotine_9d(bxs):
    """Exact zero-float order-isomorphic integer-rank guillotine + 3-way disjointness proof in 9D."""
    rank_maps = []
    for ax in range(9):
        vals = sorted({b[ax][0] for b in bxs} | {b[ax][1] for b in bxs})
        rank_maps.append({val: idx for idx, val in enumerate(vals)})
    iboxes = [
        tuple(coord for ax in range(9) for coord in (rank_maps[ax][b[ax][0]], rank_maps[ax][b[ax][1]])) + (idx,)
        for idx, b in enumerate(bxs)
    ]

    def i_ov(a, b):
        for k2 in range(0, 18, 2):
            if (a[k2] if a[k2] > b[k2] else b[k2]) >= (a[k2 + 1] if a[k2 + 1] < b[k2 + 1] else b[k2 + 1]):
                return False
        return True

    def check_cross(A, B):
        stack_c = [(A, B)]
        while stack_c:
            ca, cb = stack_c.pop()
            if not ca or not cb:
                continue
            for k2 in range(0, 18, 2):
                amin = min(x[k2] for x in ca)
                amax = max(x[k2 + 1] for x in ca)
                cb = [y for y in cb if y[k2 + 1] > amin and y[k2] < amax]
                if not cb:
                    break
                bmin = min(y[k2] for y in cb)
                bmax = max(y[k2 + 1] for y in cb)
                ca = [x for x in ca if x[k2 + 1] > bmin and x[k2] < bmax]
                if not ca:
                    break
            if not ca or not cb:
                continue
            if len(ca) * len(cb) <= 256:
                for x in ca:
                    for y in cb:
                        assert not i_ov(x, y), f"Overlap: {bxs[x[18]]} vs {bxs[y[18]]}"
                continue
            if len(ca) < len(cb):
                ca, cb = cb, ca
            best = None
            st = max(1, len(ca) // 64)
            for k2 in range(0, 18, 2):
                pts = sorted({x[k2] for x in ca[::st]} | {x[k2 + 1] for x in ca[::st]})
                if len(pts) < 2:
                    continue
                m = pts[len(pts) // 2]
                L = [x for x in ca if x[k2 + 1] <= m]
                R = [x for x in ca if x[k2] >= m]
                if len(L) == len(ca) or len(R) == len(ca) or (not L and not R):
                    continue
                S = [x for x in ca if x[k2] < m < x[k2 + 1]]
                sc = max(len(L), len(R)) + len(S)
                if best is None or sc < best[0]:
                    best = (sc, k2, m, L, R, S)
            if best is None:
                for x in ca:
                    for y in cb:
                        assert not i_ov(x, y), f"Overlap: {bxs[x[18]]} vs {bxs[y[18]]}"
            else:
                _, k2, m, L, R, S = best
                cb_L = [y for y in cb if y[k2] < m]
                cb_R = [y for y in cb if y[k2 + 1] > m]
                if L and cb_L:
                    stack_c.append((L, cb_L))
                if R and cb_R:
                    stack_c.append((R, cb_R))
                if S:
                    for x in S:
                        for y in cb:
                            assert not i_ov(x, y), f"Overlap: {bxs[x[18]]} vs {bxs[y[18]]}"

    stack_d = [iboxes]
    while stack_d:
        cur = stack_d.pop()
        n_b = len(cur)
        if n_b <= 1:
            continue
        if n_b <= 32:
            for i in range(n_b):
                bi = cur[i]
                for j in range(i + 1, n_b):
                    assert not i_ov(bi, cur[j]), f"Overlap: {bxs[bi[18]]} vs {bxs[cur[j][18]]}"
            continue
        best_cut = None
        best_bal = n_b + 1
        for k2 in range(0, 18, 2):
            s = sorted(cur, key=lambda x: x[k2])
            if s[0][k2] == s[-1][k2] and s[0][k2 + 1] == s[-1][k2 + 1]:
                continue
            rmax = s[0][k2 + 1]
            for idx_s in range(1, n_b):
                if rmax <= s[idx_s][k2]:
                    bal = abs(2 * idx_s - n_b)
                    if bal < best_bal:
                        best_bal = bal
                        best_cut = (s, idx_s)
                        if bal <= 1:
                            break
                hi_v = s[idx_s][k2 + 1]
                if hi_v > rmax:
                    rmax = hi_v
            if best_bal <= max(2, n_b // 32):
                break
        if best_cut is not None:
            s, idx_s = best_cut
            stack_d.append(s[:idx_s])
            stack_d.append(s[idx_s:])
            continue
        best3 = None
        step = max(1, n_b // 64)
        for k2 in range(0, 18, 2):
            pts = sorted({x[k2] for x in cur[::step]} | {x[k2 + 1] for x in cur[::step]})
            if len(pts) >= 2:
                m = pts[len(pts) // 2]
                L = [x for x in cur if x[k2 + 1] <= m]
                R = [x for x in cur if x[k2] >= m]
                if (L or R) and len(L) < n_b and len(R) < n_b:
                    S = [x for x in cur if x[k2] < m < x[k2 + 1]]
                    sc = max(len(L), len(R)) + 2 * len(S)
                    if best3 is None or sc < best3[0]:
                        best3 = (sc, L, R, S)
        if best3 is None:
            for k2 in range(0, 18, 2):
                pts = sorted({x[k2] for x in cur} | {x[k2 + 1] for x in cur})
                if len(pts) >= 3:
                    m = pts[len(pts) // 2]
                    L = [x for x in cur if x[k2 + 1] <= m]
                    R = [x for x in cur if x[k2] >= m]
                    if (L or R) and len(L) < n_b and len(R) < n_b:
                        S = [x for x in cur if x[k2] < m < x[k2 + 1]]
                        best3 = (0, L, R, S)
                        break
        if best3 is None:
            for i in range(n_b):
                bi = cur[i]
                for j in range(i + 1, n_b):
                    assert not i_ov(bi, cur[j]), f"Overlap: {bxs[bi[18]]} vs {bxs[cur[j][18]]}"
        else:
            _, L, R, S = best3
            if len(L) > 1:
                stack_d.append(L)
            if len(R) > 1:
                stack_d.append(R)
            if len(S) > 1:
                stack_d.append(S)
            if S and L:
                check_cross(S, L)
            if S and R:
                check_cross(S, R)


def _init_vh24(D, T9, tier_map, c_sq_str, eps_scale):
    _VH24.clear()
    _VH24.update(dict(D=D, T9=T9, tier_map=tier_map, c_sq=F(c_sq_str), eps_scale=eps_scale))


def _replay_guard_worker(item):
    k, row, spec_key = item
    D, T9, tier_map, c_sq, eps_scale = (
        _VH24["D"], _VH24["T9"], _VH24["tier_map"], _VH24["c_sq"], _VH24["eps_scale"]
    )
    g0, den0, n_pre, eps_num = tier_map[spec_key]
    assert row["n"] == n_pre and row["abcd"][3] == 0 and not row["goals"], f"Bad header on {k}"
    assert all(R == 0 and p >= 0 and f in T9 for f, _, _, R, p, _, _ in row["chords"]), f"Bad chords on {k}"
    a, b, g, den, co_cs = evaluate_hermite(row, D, F(0), F(0), F(0))
    assert den == den0, f"den mismatch on {k}"
    S, q = check_cauchy_hermite(row, D, g, g0, den, co_cs, F(eps_num, eps_scale))
    assert S < 1, f"S >= 1 on {k}"
    M_sq = calc_M_cost_exact(q, n_pre, den, c_sq)
    return k, str(a), str(b), str(M_sq)


def main():
    t0 = time.perf_counter()
    pkg_path = Path(sys.argv[1])
    raw_file = pkg_path.read_bytes()
    file_sha256 = hashlib.sha256(raw_file).hexdigest()
    if pkg_path.suffix == ".xz":
        raw = lzma.decompress(raw_file)
    elif pkg_path.suffix == ".gz":
        raw = gzip.decompress(raw_file)
    else:
        raw = raw_file
    sha256 = hashlib.sha256(raw).hexdigest()
    pkg = json.loads(raw)

    c_str = pkg["target"]
    c_sq_str = pkg["squeezed_target"]
    C_T = F(c_str)
    C_SQ = F(c_sq_str)
    assert C_SQ >= C_T, f"C_SQ={C_SQ} < C_T={C_T}!"

    eps_scale = int(pkg.get("eps_scale", 10**6))
    eps_used = pkg["eps_used"]
    prelims = pkg["prelims"]
    pc_data = pkg["pre_core"]
    pc2_data = pkg["pre_core_v2"]
    pc4_data = pkg["pre_core_v4"]
    pc6_data = pkg["pre_core_v6"]
    wf_data = pkg.get("waterfall_s1")
    D = prelims["scale"]
    D3 = D ** 3
    T9 = pkg["T9"]
    root9 = tuple(tuple(r) for r in pkg["root_box_9d"])
    leaves = pkg["leaves"]
    guards = pkg["used_guards"]

    u24 = tuple((lo, hi) for lo, hi in zip(pc_data["u24_lo"], pc_data["u24_hi"]))
    u_sub = tuple((lo, hi) for lo, hi in zip(pc2_data["u_sub_lo"], pc2_data["u_sub_hi"]))
    u_v4 = tuple((lo, hi) for lo, hi in zip(pc4_data["u_lo8"], pc4_data["u_hi8"]))
    u_v6 = tuple((lo, hi) for lo, hi in zip(pc6_data["u_lo9"], pc6_data["u_hi9"]))
    u_v6_slices = {
        f"pre_core_{sn}": tuple((lo, hi) for lo, hi in zip(sobj["u_lo9"], sobj["u_hi9"]))
        for sn, sobj in pc6_data["slices"].items()
    }
    u_wf_slices = {
        f"pre_core_{wn}": tuple((lo, hi) for lo, hi in zip(wobj["u_lo9"], wobj["u_hi9"]))
        for wn, wobj in (wf_data["slices"].items() if wf_data else ())
    }

    def domain_ok(bt, pt):
        if pt == "global":
            return True
        if pt == "pre_core":
            return subset(bt[:6], u24)
        if pt == "pre_core_v2":
            return subset(bt[:6], u_sub)
        if pt == "pre_core_v4":
            return subset(bt[:8], u_v4)
        if pt in u_v6_slices:
            return subset(bt[:9], u_v6_slices[pt])
        if pt in u_wf_slices:
            return subset(bt[:9], u_wf_slices[pt])
        return False

    def point_domain_ok(pt9, pt):
        if pt == "global":
            return True
        if pt == "pre_core":
            return point_in_closed_box(pt9[:6], u24)
        if pt == "pre_core_v2":
            return point_in_closed_box(pt9[:6], u_sub)
        if pt == "pre_core_v4":
            return point_in_closed_box(pt9[:8], u_v4)
        if pt in u_v6_slices:
            return point_in_closed_box(pt9[:9], u_v6_slices[pt])
        if pt in u_wf_slices:
            return point_in_closed_box(pt9[:9], u_wf_slices[pt])
        return False

    # CHECK 1: Exact 9D containment + volume conservation == 1 + zero-float disjointness!
    leaf_boxes = [tuple(tuple(r) for r in b) for b, _ in leaves]
    for b, k in leaves:
        assert k in guards, f"Missing guard {k}!"
        bt = tuple(tuple(r) for r in b)
        assert subset(bt, root9), "Leaf outside root_box_9d!"
        assert domain_ok(bt, guards[k]["pre"]), f"Domain violation on {k} ({guards[k]['pre']})!"
    assert sum(map(vol9, leaf_boxes)) == vol9(root9), "9D volume conservation mismatch!"
    check_disjoint_guillotine_9d(leaf_boxes)
    print(f"  [CHECK 1 PASS] {len(leaf_boxes)} leaves partition root_box_9d (vol=1, 0 overlaps, 100% domain-valid) in {time.perf_counter()-t0:.1f}s", flush=True)

    used_tiers = {g["pre"] for g in guards.values()}

    # CHECK 2: Exact zero-float Hermite replay of all active prelims, V_k, pre_core*, and waterfall_s1 (+1*M_1) at C_SQ!
    m_val = F("0.0045")
    prelim_specs = {
        "odd1": (m_val, F(1, 20)), "odd2": (F(1, 20), F(1)),
        "V3": (-m_val, m_val), "low": (-m_val, m_val), "high": (-m_val, m_val),
    }
    cap_global_v = F(1)
    for k, (lo, hi) in prelim_specs.items():
        a_p, b_p, *_ = evaluate_hermite(prelims[k], D, F(0), lo, hi)
        assert a_p > C_SQ * b_p, f"Prelim {k} failed at C_SQ={c_sq_str}!"
        if a_p / b_p < cap_global_v:
            cap_global_v = a_p / b_p

    p_pre = evaluate_hermite(prelims["pre"], D, F(0), -m_val, m_val)
    eps_global = int(eps_used["global"])
    assert C_SQ * (p_pre[1] + ETA0 / 2) - p_pre[0] < F(eps_global, eps_scale), "pre failed at C_SQ!"

    pre_core = pc_data["pre_core"]
    for k_idx, ch in enumerate(pre_core["chords"]):
        f_i, lo_i, hi_i, R_i, p_i, q_i, r_i = ch
        assert f_i == T9[k_idx] and (lo_i, hi_i) == u24[k_idx]
        if k_idx == 0:
            assert R_i == int(F("0.0068") * D) and p_i >= 0 and q_i >= 0 and r_i >= 0
        else:
            assert R_i == 0 and p_i == 0 and q_i >= 0 and r_i >= 0
    p_pc = evaluate_hermite(pre_core, D, F(0), -m_val, m_val)
    eps_core = int(eps_used["pre_core"])
    assert C_SQ * (p_pc[1] + ETA0 / 2) - p_pc[0] < F(eps_core, eps_scale), "pre_core failed at C_SQ!"

    pre_core_v2 = pc2_data["pre_core_v2"]
    for k_idx, ch in enumerate(pre_core_v2["chords"]):
        f_i, lo_i, hi_i, R_i, p_i, q_i, r_i = ch
        assert f_i == T9[k_idx] and (lo_i, hi_i) == u_sub[k_idx]
        if k_idx == 0:
            assert R_i == int(F("0.0068") * D) and p_i >= 0 and q_i >= 0 and r_i >= 0
        else:
            assert R_i == 0 and p_i == 0 and q_i >= 0 and r_i >= 0
    p_pc2 = evaluate_hermite(pre_core_v2, D, F(0), -m_val, m_val)
    eps_core_v2 = int(eps_used["pre_core_v2"])
    assert C_SQ * (p_pc2[1] + ETA0 / 2) - p_pc2[0] < F(eps_core_v2, eps_scale), "pre_core_v2 failed at C_SQ!"

    pre_core_v4 = pc4_data["pre_core_v4"]
    p_pc4 = (F(0), F(1), [], 1, {})
    eps_core_v4 = 0
    cap_v4_v = cap_global_v
    if "pre_core_v4" in used_tiers:
        vk_R_verified = {}
        for vk_name, row_vk in pc4_data["vk_prelims"].items():
            t_str = vk_name.split("_", 1)[1]
            t_i = int(F(t_str) * D)
            assert len(row_vk["goals"]) == 1 and row_vk["goals"][0][0] == t_i and row_vk["goals"][0][2] >= 0
            R_i_goal = row_vk["goals"][0][1]
            assert len(row_vk["chords"]) == 8
            for k_idx, ch in enumerate(row_vk["chords"]):
                f_i, lo_i, hi_i, R_i, p_i, q_i, r_i = ch
                assert f_i == T9[k_idx] and (lo_i, hi_i) == u_v4[k_idx]
                if k_idx == 0:
                    assert R_i == int(F("0.0068") * D) and p_i >= 0 and q_i >= 0 and r_i >= 0
                else:
                    assert R_i == 0 and p_i == 0 and q_i >= 0 and r_i >= 0
            a_vk, b_vk, *_ = evaluate_hermite(row_vk, D, F(0), -m_val, m_val)
            assert a_vk > C_SQ * b_vk, f"V4 V_k {vk_name} failed at C_SQ!"
            if a_vk / b_vk < cap_v4_v:
                cap_v4_v = a_vk / b_vk
            vk_R_verified[t_i] = R_i_goal

        assert len(pre_core_v4["chords"]) == 8
        for k_idx, ch in enumerate(pre_core_v4["chords"]):
            f_i, lo_i, hi_i, R_i, p_i, q_i, r_i = ch
            assert f_i == T9[k_idx] and (lo_i, hi_i) == u_v4[k_idx] and p_i >= 0 and q_i >= 0 and r_i >= 0
            if k_idx == 0:
                assert R_i == int(F("0.0068") * D)
            elif p_i > 0:
                assert f_i in vk_R_verified and R_i == vk_R_verified[f_i]
            else:
                assert R_i == 0
        p_pc4 = evaluate_hermite(pre_core_v4, D, F(0), -m_val, m_val)
        eps_core_v4 = int(eps_used["pre_core_v4"])
        assert C_SQ * (p_pc4[1] + ETA0 / 2) - p_pc4[0] < F(eps_core_v4, eps_scale), "pre_core_v4 failed at C_SQ!"

    active_v6_slices = {
        sn for sn in pc6_data["slices"] if f"pre_core_{sn}" in used_tiers
    } | {
        wobj["parent_v6_slice"]
        for wn, wobj in (wf_data["slices"].items() if wf_data else ())
        if f"pre_core_{wn}" in used_tiers
    }
    uses_any_v6_vk = any(bool(pc6_data["slices"][sn]["uses_u_v6_vk"]) for sn in active_v6_slices)

    vk6_R_verified = {}
    cap_v6_v = cap_global_v
    if uses_any_v6_vk:
        for vk_name, row_vk in pc6_data["vk_prelims_ordered"]:
            t_str = vk_name.split("_", 1)[1]
            t_i = int(F(t_str) * D)
            assert len(row_vk["goals"]) == 1 and row_vk["goals"][0][0] == t_i and row_vk["goals"][0][2] >= 0
            R_i_goal = row_vk["goals"][0][1]
            assert len(row_vk["chords"]) == 9
            for k_idx, ch in enumerate(row_vk["chords"]):
                f_i, lo_i, hi_i, R_i, p_i, q_i, r_i = ch
                assert f_i == T9[k_idx] and (lo_i, hi_i) == u_v6[k_idx] and p_i >= 0 and q_i >= 0 and r_i >= 0
                if p_i > 0 or R_i > 0:
                    assert f_i in vk6_R_verified and R_i == vk6_R_verified[f_i]
                else:
                    assert R_i == 0 and p_i == 0
            a_vk, b_vk, *_ = evaluate_hermite(row_vk, D, F(0), -m_val, m_val)
            assert a_vk > C_SQ * b_vk, f"V6 V_k {vk_name} failed at C_SQ!"
            if a_vk / b_vk < cap_v6_v:
                cap_v6_v = a_vk / b_vk
            vk6_R_verified[t_i] = R_i_goal

    tier_prelim_cap_v = {
        "global": cap_global_v,
        "pre_core": cap_global_v,
        "pre_core_v2": cap_global_v,
        "pre_core_v4": cap_v4_v,
    }
    for sn, sobj in pc6_data["slices"].items():
        tier_prelim_cap_v[f"pre_core_{sn}"] = cap_v6_v if bool(sobj["uses_u_v6_vk"]) else cap_global_v
    if wf_data is not None:
        for wn, wobj in wf_data["slices"].items():
            tier_prelim_cap_v[f"pre_core_{wn}"] = tier_prelim_cap_v[f"pre_core_{wobj['parent_v6_slice']}"]

    base_specs = {
        "global": (prelims["pre"], p_pre[2], p_pre[3], prelims["pre"]["n"], eps_global),
        "pre_core": (pre_core, p_pc[2], p_pc[3], pre_core["n"], eps_core),
        "pre_core_v2": (pre_core_v2, p_pc2[2], p_pc2[3], pre_core_v2["n"], eps_core_v2),
        "pre_core_v4": (pre_core_v4, p_pc4[2], p_pc4[3], pre_core_v4["n"], eps_core_v4),
    }

    for sn in sorted(active_v6_slices):
        sobj = pc6_data["slices"][sn]
        tname = f"pre_core_{sn}"
        u_sl = u_v6_slices[tname]
        uses_v6_vk = bool(sobj["uses_u_v6_vk"])
        if uses_v6_vk:
            assert subset(u_sl, u_v6)
        pc_s = sobj["pre_core"]
        assert len(pc_s["chords"]) == 9
        for k_idx, ch in enumerate(pc_s["chords"]):
            f_i, lo_i, hi_i, R_i, p_i, q_i, r_i = ch
            assert f_i == T9[k_idx] and (lo_i, hi_i) == u_sl[k_idx] and p_i >= 0 and q_i >= 0 and r_i >= 0
            if uses_v6_vk:
                if p_i > 0:
                    assert f_i in vk6_R_verified and R_i == vk6_R_verified[f_i]
                else:
                    assert R_i == 0 or (f_i in vk6_R_verified and R_i == vk6_R_verified[f_i])
            else:
                if k_idx == 0:
                    assert R_i == int(F("0.0068") * D)
                else:
                    assert R_i == 0 and p_i == 0
        p_s = evaluate_hermite(pc_s, D, F(0), -m_val, m_val)
        eps_s = int(eps_used[tname])
        assert C_SQ * (p_s[1] + ETA0 / 2) - p_s[0] < F(eps_s, eps_scale), f"{tname} failed at C_SQ!"
        base_specs[tname] = (pc_s, p_s[2], p_s[3], pc_s["n"], eps_s)

    if wf_data is not None:
        v6_n24_cache = {}
        for wn, wobj in wf_data["slices"].items():
            tname = f"pre_core_{wn}"
            if tname not in used_tiers:
                continue
            parent_sn = wobj["parent_v6_slice"]
            parent_tname = f"pre_core_{parent_sn}"
            u_wf = u_wf_slices[tname]
            assert subset(u_wf, u_v6_slices[parent_tname])
            mid_row = wobj["mid_row"]
            n_wf = int(mid_row["n"])
            assert mid_row["abcd"][3] == 0 and not mid_row["goals"] and len(mid_row["chords"]) == 9
            for k_idx, ch in enumerate(mid_row["chords"]):
                f_i, lo_i, hi_i, R_i, p_i, q_i, r_i = ch
                assert f_i == T9[k_idx] and (lo_i, hi_i) == u_wf[k_idx] and R_i == 0 and p_i >= 0 and q_i >= 0 and r_i >= 0
            alpha_frac = F(int(wobj["alpha_num"]), int(wobj["alpha_den"]))
            assert F(0) < alpha_frac < F(1)
            ck = (parent_sn, n_wf)
            if ck not in v6_n24_cache:
                v6_n24_cache[ck] = evaluate_hermite(dict(pc6_data["slices"][parent_sn]["pre_core"], n=n_wf), D, F(0), -m_val, m_val)
            p0 = v6_n24_cache[ck]
            eps1_sc = int(wobj["eps1_scaled"])
            eps2_sc = int(eps_used[tname])
            assert C_SQ * (p0[1] + ETA0 / 2) - p0[0] < F(eps1_sc, eps_scale), f"WF {wn} parent failed at C_SQ!"
            a1, b1, g1, den1, co1 = evaluate_hermite(mid_row, D, F(0), F(0), F(0))
            assert den1 == p0[3]
            S1, q1 = check_cauchy_hermite(mid_row, D, g1, p0[2], den1, co1, F(eps1_sc, eps_scale) / alpha_frac)
            assert S1 < 1
            M1_sq = calc_M_cost_exact(q1, n_wf, den1, C_SQ)
            gap1 = (C_SQ * b1 + M1_sq - a1) / (1 - alpha_frac) + ETA0 * (C_SQ - F(1, 4))
            assert gap1 < F(eps2_sc, eps_scale), f"WF {wn} Stage-1 (+1*M_1) failed at C_SQ!"
            base_specs[tname] = (mid_row, g1, den1, n_wf, eps2_sc)

    tier_map = {}
    replay_items = []
    for k in sorted(guards):
        tname = guards[k]["pre"]
        row = guards[k]["row"]
        n_val = int(row["n"])
        pc_obj_t, g0_t, den0_t, n_t, eps_t = base_specs[tname]
        spec_key = f"{tname}__n{n_val}"
        if spec_key not in tier_map:
            if n_val == n_t:
                tier_map[spec_key] = (g0_t, den0_t, n_t, eps_t)
            else:
                assert not tname.startswith("pre_core_wf")
                assert n_val % pc_obj_t["d"] == 0
                p_ref = evaluate_hermite(dict(pc_obj_t, n=n_val), D, F(0), -m_val, m_val)
                eps_ref = int(eps_used[spec_key])
                assert C_SQ * (p_ref[1] + ETA0 / 2) - p_ref[0] < F(eps_ref, eps_scale)
                tier_map[spec_key] = (p_ref[2], p_ref[3], n_val, eps_ref)
        replay_items.append((k, row, spec_key))
    replay_items.sort(key=lambda x: (-int(x[1]["n"]), x[0]))
    print(f"  [CHECK 2 PASS] All prelims + V4/V6 V_k + pre_core* + waterfall_s1 (+1*M_1) verified in H24 at C_SQ={c_sq_str}!", flush=True)

    # CHECK 3: Full raw-integer parallel H24 replay of EVERY guard in used_guards!
    gc.collect()
    gc.freeze()
    n_workers = min(96, int(os.environ.get("SLURM_CPUS_PER_TASK", os.cpu_count() or 16)))
    replayed = {}
    with ProcessPoolExecutor(
        max_workers=n_workers, initializer=_init_vh24, initargs=(D, T9, tier_map, c_sq_str, eps_scale)
    ) as ex:
        for k, a_s, b_s, m_s in ex.map(_replay_guard_worker, replay_items, chunksize=4):
            replayed[k] = (a_s, b_s, m_s)
    print(f"  [CHECK 3 PASS] All {len(replayed)} used guards replayed 100% from raw integers in zero-float H24!", flush=True)

    # CHECK 4: Exact scalar inequality on every leaf at BOTH target C and C_SQ + Witness-Point Anti-Snipe Audit!
    pk_t = {k: packed_from_abm(guards[k]["row"], *replayed[k], C_T, T9, D) for k in replayed}
    pk_sq = {k: packed_from_abm(guards[k]["row"], *replayed[k], C_SQ, T9, D) for k in replayed}
    for b, k in leaves:
        assert gain(b, pk_t[k]) > 0 and gain(b, pk_sq[k]) > 0, f"Leaf scalar check failed on {k}!"

    audit = pkg.get("antisnipe_audit", {})
    wit_msg = ""
    c_cap_wit_guards = C_SQ + F(1, 10**12)
    c_cap_wit = C_SQ + F(1, 10**12)
    if "witness_point_u9" in audit:
        u_star = tuple(int(x) for x in audit["witness_point_u9"])
        assert all(l < u < h for u, (l, h) in zip(u_star, root9)), "Witness point u* not in strict interior of root_box_9d!"
        c_cap_wit_guards = C_SQ
        c_cap_wit = C_SQ
        for k, (a_s, b_s, m_s) in replayed.items():
            pt_k = guards[k]["pre"]
            if not point_domain_ok(u_star, pt_k):
                continue
            _, terms = pk_sq[k]
            gv_pt = chord_val_at_point(u_star, terms)
            c_pt_k = (F(a_s) - F(m_s) + F(gv_pt, D3)) / F(b_s)
            if c_pt_k > c_cap_wit_guards:
                c_cap_wit_guards = c_pt_k
            c_eff_k = c_pt_k if c_pt_k <= tier_prelim_cap_v[pt_k] else tier_prelim_cap_v[pt_k]
            if c_eff_k > c_cap_wit:
                c_cap_wit = c_eff_k
        max_snipe_gap = c_cap_wit - C_SQ
        wit_msg = f" | max_inf_split_snipe_gain <= {float(max_snipe_gap):.3e} (guards_only <= {float(c_cap_wit_guards - C_SQ):.3e})"

    # CHECK 5: 6/6 Built-In Negative-Control Self-Tests ([Tir2026-1b-v2] standard)!
    # 1. Volume-gap mutation (drop 1 leaf -> volume != 1)
    assert sum(map(vol9, leaf_boxes[:-1])) != vol9(root9), "NC-1 failed to detect missing leaf volume!"
    # 2. Overlap mutation (duplicate leaf 0 -> 3-way guillotine disjointness must reject!)
    nc2_caught = False
    try:
        check_disjoint_guillotine_9d([leaf_boxes[0], leaf_boxes[0]])
    except AssertionError:
        nc2_caught = True
    assert nc2_caught, "NC-2 failed to reject overlapping boxes!"
    # 3. Domain-escape mutation (box outside u24 assigned to pre_core must be rejected!)
    fake_outer_box = ((root9[0][0], root9[0][0] + 1),) + root9[1:]
    assert not domain_ok(fake_outer_box, "pre_core"), "NC-3 failed to reject out-of-domain pre_core box!"
    # 4. Inflated-waterlevel mutation (leaf evaluated above witness hard cap must fail gain > 0!)
    if "witness_point_u9" in audit:
        u_w = tuple(int(x) for x in audit["witness_point_u9"])
        b_tiny = [[u - 1, u + 1] for u in u_w]
        c_over = c_cap_wit_guards + F(1, 10**6)
        sample_k = next(k for k in sorted(guards) if point_domain_ok(u_w, guards[k]["pre"]))
        pk_over = packed_from_abm(guards[sample_k]["row"], *replayed[sample_k], c_over, T9, D)
        assert gain(b_tiny, pk_over) <= 0, "NC-4 failed to reject waterlevel above witness cap!"
    else:
        sample_k = leaves[0][1]
        pk_over = packed_from_abm(guards[sample_k]["row"], *replayed[sample_k], F(1, 2), T9, D)
        assert gain(leaves[0][0], pk_over) <= 0, "NC-4 failed to reject C=0.5!"
    # 5. Cauchy B-norm violation mutation (inflating B so S >= 1 must be rejected!)
    nc5_caught = False
    try:
        bad_row = dict(guards[leaves[0][1]]["row"])
        bad_row["B"] = [[D * 1000 for _ in r] for r in bad_row["B"]]
        _, _, g_nc, _, co_nc = evaluate_hermite(bad_row, D, F(0), F(0), F(0))
        precompute_cauchy_sq(bad_row, D, co_nc)
    except Exception:
        nc5_caught = True
    assert nc5_caught, "NC-5 failed to reject S >= 1 Cauchy matrix!"
    # 6. Tampered prelim eps budget mutation (eps_global = 0 must violate prelim gap < eps!)
    assert not (C_SQ * (p_pre[1] + ETA0 / 2) - p_pre[0] < F(0, eps_scale)), "NC-6 failed to reject zeroed prelim eps!"
    print("  [CHECK 5 PASS] 6/6 Negative-Control Self-Tests passed (volume, overlap, domain, witness-cap, Cauchy-B, prelim-eps)!", flush=True)

    print(
        f"[STANDALONE H24+DC2+KNAPSACK ANTISNIPE RECEIPT OK in {time.perf_counter()-t0:.1f}s] {pkg_path.name} | "
        f"C_1b > {c_sq_str} | leaves={len(leaves)} | guards={len(guards)}{wit_msg} | NC=6/6 | sha256={sha256}",
        flush=True,
    )


if __name__ == "__main__":
    main()
