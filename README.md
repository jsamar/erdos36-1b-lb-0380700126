# Certified Lower Bound $C_{1b} > 0.380700126785831$ for Erdős's Minimum Overlap Problem (`1b`)

**Author:** J. P. Samar (`@jsamar`)  
**Date:** 20 December 2026  
**Citation:** `[Sam2026o]` (building on `[Astra2026]` and `[NW2026L]`)

## Certified Bound

$$C_{1b} > \frac{380700126785831}{10^{15}} = 0.380700126785831$$

- **Improvement over prior public record (`[Tir2026-1b-v2]`, `0.38068352*`):** $+1.6606785831 \times 10^{-5}$ ($+16.61\text{ ppm}$).
- **Method:** 9-dimensional Fourier-moment branch-and-bound (`T9 = (3.14, 25, 30, 27.5, 23, 35.75, 18, 32.5, 50)`) with hierarchical `V4`/`V6` odd-asymmetry prelims, Stage-1 Cubic Hermite Bernstein Waterfalls (exact $+1 \cdot M_1$ bound), and 4-layer `H24` ($n = 24{,}000$) anti-snipe polishing & minimal-cover guard pruning.
- **Certificate size & structure:**
  - `841` minimal-cover raw-integer guard rows (pruned $88.69\%$ from `7,439` original guards)
  - `327,240` disjoint closed 9D leaves partitioning `root_box_9d` with exact integer volume conservation (`vol = 1`, `0` overlaps)
  - Anti-snipe interior rational witness `u*` audit capping maximum theoretical infinite-split retargeting gain on the guard pool at $5.778 \times 10^{-8}$.

## Files & SHA-256 Checksums

- `c1b_lb_0380700126_h24.json.xz` (`16,406,980` bytes):  
  `26b170574d0cc05e83eaa03da58d9516bfe2dba138988579380762948d9a75c8`
- Decompressed JSON (`VERIFIED_PRIVATE_WL9D_H24_ANTISNIPE_0380700.json`, `143 MB`):  
  `06cc5792785efbc32cd1ec6884e88099c54569eb7b3064e9ecee5d6cc8395326`
- `verify_c1b_lb_9d_h24.py`: 100% pure-Python standard-library zero-float verifier (`fractions.Fraction` / arbitrary-precision `int`, zero `float` arithmetic in any bound check).
- `verify.py`: Exact fixed-point integer trig / core helper module (building on `[Astra2026]`).
- `check.sh`: One-command SHA-256 + full zero-float verification script.

## Reproduction (Pure Python 3 Stdlib, Zero External Dependencies)

```bash
chmod +x check.sh
./check.sh
```

Or directly:

```bash
python3 verify_c1b_lb_9d_h24.py c1b_lb_0380700126_h24.json.xz
```

The verifier replays from raw integers:
1. Exact 9D root-box containment, tier domain containment, volume conservation (`== 1`), and integer-rank disjointness of all `327,240` leaves.
2. All 5 global prelims, all `V4`/`V6` odd-asymmetry prelims, `pre_core`, `pre_core_v2`, `pre_core_v4`, all `pre_core_v6` slices, and all active Stage-1 Hermite Waterfalls (exact $+1 \cdot M_1$) in pure-Python zero-float `H24` ($n = 24{,}000$) at $C = 0.380700126785831$.
3. All `841` minimal-cover guards from raw integers in zero-float `H24` at $C = 0.380700126785831$.
4. Exact scalar positivity `gain(leaf, guard) > 0` on all `327,240` leaves at both `0.380700` and `0.380700126785831`, plus the interior rational witness audit.

## Attribution & AI Disclosure

Prepared with AI assistance (Google Antigravity / Gemini) under J. P. Samar's direction, review, and verification. Builds on the Fourier-moment framework of `[Astra2026]` and `[NW2026L]`. Thanks to Sonny for sharing earlier insights on this lower bound. Independent third-party replay is welcome!
