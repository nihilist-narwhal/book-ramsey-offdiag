# Sharp Bounds, Universal Partial-Spread Families, and Extremal Dichotomies for Off-Diagonal Book Ramsey Numbers

[![Lean 4.33.1](https://img.shields.io/badge/Lean-v4.33.1-blue)](#2-lean-4331-pure-kernel-verification)
[![Python 3](https://img.shields.io/badge/Python-3.10%2B-green)](#quick-verification)

This repository contains the manuscript (`paper.typ`, `paper.pdf`, `paper.tex`), standalone Python verifier (`verify.py`), primary-source literature review (`LITERATURE_REVIEW.md`), and pure-kernel Lean 4.33.1 formal certificates (`lean/`) for six theorems resolving the principal open fronts for off-diagonal book Ramsey numbers $R(B_{n-k}, B_n)$.

## Headline Results

1. **Theorem 1 — Sharp $k = 4$ Even-$n$ Upper Bound & Exact Double-Counting Parity Law:**
   - Proves **$R(B_{n-4}, B_n) \le 4n - 7$ for every even $n \ge 4$ with $n \ne 70$** — the first uniform improvement over Parsons–Rousseau–Sheehan (1978) for any $k \ge 4$ (unique candidate $\operatorname{srg}(273, 136, 65, 70)$ at $n = 70$). Immediately sharpens Radziszowski's DS1.18 Table IXa: **$R(B_4, B_8) \le 25$**, **$R(B_6, B_{10}) \le 33$**, **$R(B_8, B_{12}) \le 41$**.
   - Establishes the exact neighborhood double-counting law $2 A \mathbf{x} = (S_x + 1)\mathbf{1} - \mathbf{w}$ ($w_v = x_v^2 + x_v + \Delta(v)$), forcing even vertex book-deficiency $\Delta(v)$ for all $n \ge 5$.

2. **Theorem 2 — Complete Zero-Deficiency SRG Dichotomy & Two Unconditional Infinite Exact $4n - 2k + 2$ Families:**
   - Proves the exact SRG factorization $(v - 1 - d)\mu - d(d - \lambda - 1) = -(d - 2\mu)(d - \lambda - \mu - 1) = 0$ at $v = 4n - 2k + 1$, partitioning extremal SRGs into Class I ($d = 2n - k$, empty for odd $k$, finite for every fixed even $k$) and Class II ($d = 2n - 4k/3$, $3 \mid k$, Menon at $k = 3$, finite for every fixed $k = 3t \ge 6$).
   - Establishes two unconditional infinite exact $4n - 2k + 2$ families ($k \to \infty$) via orthogonal polar graphs $\overline{O^+(2m, 2)}$ ($m \ge 3$) and $O^-(2m, 2)$ ($m \ge 4$), yielding new exact values starting at **$R(B_{121}, B_{142}) = 528$** and **$R(B_{110}, B_{137}) = 496$** beyond Nikiforov–Rousseau (2005) / DS1.18 Table IXb ($v \le 280$).

3. **Theorem 3 — Unconditional Infinite Exact Non-Square $k = 3$ Families ($R(B_{n-3}, B_n) = 4n - 5$) & 8 Sporadic Exact Values:**
   - Elementary zero-Dirichlet pure-Cayley $m = 3^{2k}$ family: **$R(B_{(3^{2k}-3)/2}, B_{(3^{2k}+3)/2}) = 2 \cdot 3^{2k} + 1$** ($19, 163, 1459, 13123, \dots$).
   - Back-circulant partial-spread product over $\mathbb{F}_q^2$ for all prime powers $q \equiv 3 \pmod 4$ (Dirichlet $q \equiv 19, 23 \pmod{28}$ covering both $n \equiv 2, 6 \pmod 8$; elementary $q = p^{6k+1}$; **32 exact values for $q \le 300$**, e.g., **$R(B_{59}, B_{62}) = 243$**, **$R(B_{179}, B_{182}) = 723$**, **$R(B_{263}, B_{266}) = 1059$**, **$R(B_{479}, B_{482}) = 1923$**).
   - **8 new sporadic exact values:** $R(B_5, B_8) = 27$, $R(B_6, B_9) = 31$, $R(B_9, B_{12}) = 43$, $R(B_{10}, B_{13}) = 47$, $R(B_{11}, B_{14}) = 51$, $R(B_{13}, B_{16}) = 59$, $R(B_{17}, B_{20}) = 75$, and $R(B_{19}, B_{22}) = 83$.

4. **Theorem 4 — Universal Partial-Spread Odd-$k$ Family & Disjoint 8-Block Szekeres $k = 2$ Family:**
   - **First unconditional infinite family hitting $4n - 2k + 1$ for EVERY odd $1 \le k \le q$** (including composite odd $k = 15$ and non-prime $\mathbb{F}_{27}^2$) across all prime powers $q \equiv 3 \pmod 4$, pinning $2q^2 + 1 \le R(B_{(q^2-k)/2}, B_{(q^2+k)/2}) \le 2q^2 + 2$ (exact at $k = 1$ and non-square $k = 3$).
   - **Disjoint positive-density 8-block Szekeres $k = 2$ family:** $R(B_{Q-2}, B_Q) = 4Q - 3$ for every prime power $Q \ge 7, Q \equiv 3 \pmod 4$; the Dirichlet prime subfamily $Q \equiv 23 \pmod{72}$ is provably 100% disjoint from both Dai–Lin Lemma 1.1 and companion paper Theorem 5 (**$R(B_{21}, B_{23}) = 89$**, **$R(B_{77}, B_{79}) = 313$**, **$R(B_{165}, B_{167}) = 665$**).
   - Complementary Baer-coset switching ($k = q$, $V = q^2 + 1$) and Menon $H_4 \otimes P_q$ non-square $k = 3$ family ($4q + 1 \le R(B_{q-1}, B_{q+2}) \le 4q + 3$).

5. **Theorem 5 — Even-$n$ $k = 2$: Obstructions, 5 New Exact Values, & Bonus Parabola–Paley Family:**
   - Three unconditional all-even-$n$ parity obstructions, spectral/trace and exhaustive $t = 4$, $H_{12}$ ($23{,}849$ branches), and $R_q$-reflected Szekeres ($864$ quads) barriers, plus $+1$-co-degree barriers for Master-HCS $t = 1$ and Frobenius $\mathbb{F}_q \rtimes \mathbb{Z}_4$.
   - Paley-fixed single-sequence PAF reduction resolving **5 new exact even-$n$ values** beyond Wesley / Lidický et al. ($n \le 21$): **$R(B_{20}, B_{22}) = 85$**, **$R(B_{22}, B_{24}) = 93$**, **$R(B_{24}, B_{26}) = 101$**, **$R(B_{26}, B_{28}) = 109$**, and **$R(B_{28}, B_{30}) = 117$** (Paley-fixed $q = 29, V = 116$).
   - Bonus closed-form Parabola–Paley diagonal family on $\mathbb{Z}_2 \times \mathbb{F}_m^2$ ($m \equiv 3 \pmod 4$): **$R(B_{m^2}, B_{m^2}) \ge 4m^2 + 1$**.

6. **Theorem 6 — Mod-4 Parity Law & HCS Trace Obstruction:**
   - Proves $k \equiv r - 2 \pmod 4$ for symmetric conference tensors $M \otimes C_N + E \otimes I_N$ ($N \ge 6$; $r = 2 \implies k = 0$, ruling out infinite families for all $k \equiv 0 \pmod 4, k \ge 4$ and all odd $k \ge 1$) and $|\sum(\sigma_i - k)| \le t/2$ for unbordered and bordered HCS matrices.

## Quick Verification

### 1. Python Verifier (~5.4 seconds, zero external dependencies)
```bash
python3 -B verify.py              # All 6 theorems (symbolic + 76 raw full-V(V-1)/2 bitset checks up to V = 1,458)
python3 -B verify.py --fast       # Same symbolic proofs + 71 raw checks up to V = 722 (~1.1s)
python3 -B verify.py --exhaustive # Also verifies the 23,849-branch H_12 enumeration
```

### 2. Lean 4.33.1 Pure-Kernel Verification
All Lean certificates in `lean/` (9 modules, 3,884 lines, namespace `BookRamseyOffDiag`) compile cleanly via `lake build` in **19.1s wall** (1,945 jobs, cached Mathlib v4.33.1) with **zero errors**, **zero warnings**, **zero `sorry`**, **zero `native_decide` / `Lean.ofReduceBool`**, **zero custom axioms** (all 24 exported theorems depend strictly on `[propext, Classical.choice, Quot.sound]`), and zero option overrides:

```bash
cd lean
lake exe cache get
lake build
```

**General reduction & infinite-family theorems (7 theorems, full generality):** `oddCB_bookFree`, `oddCB_conf_bookFree` (`OddCompBlock.lean`); `compBlock_bookFree`, `evenCB_bookFree` (`EvenCompBlock.lean`); `szekeres8_k2_bookFree` (`Szekeres8K2.lean`, both $\varepsilon = \pm 1$); `partialSpread_oddK_bookFree` (`PartialSpreadOddK.lean`, arbitrary finite field $\mathbb{F}_q$ with $q \equiv 3 \pmod 4$ and odd $1 \le k \le q$); `orthOplus_bookFree` (`OrthogonalPolar.lean`, all $m \ge 3$ via Walsh–Hadamard character sums over $\mathbb{F}_2^{2m}$).

**Concrete pure-kernel certificates (16 bounds up to $V = 722$, combined in `bookRamseyOffDiag_certified_suite`):**

| Theorem (`BookRamseyOffDiag.*`) | Family / Params | $V$ | Certified Lower Bound | Status |
|---|---|---:|---|---|
| `ramsey_orth_Oplus8_29_38_ge_136` | Thm 2, $\overline{O^+(8,2)}, k=9$ | 135 | $R(B_{29}, B_{38}) \ge 136$ | Exact ($= 136$, Table IXb) |
| `ramsey_orth_Oplus10_121_142_ge_528` | Thm 2, $\overline{O^+(10,2)}, k=21$ | 527 | $R(B_{121}, B_{142}) \ge 528$ | **New exact ($= 528$, $v > 280$)** |
| `ramsey_k3_5_8_ge_27` | Thm 3, sporadic $\mathbb{Z}_{13}$ | 26 | $R(B_5, B_8) \ge 27$ | **New $k=3$ exact ($= 27$)** |
| `ramsey_k3_6_9_ge_31` | Thm 3, sporadic $\mathbb{Z}_{15}$ (odd $n$) | 30 | $R(B_6, B_9) \ge 31$ | **New $k=3$ exact ($= 31$)** |
| `ramsey_k3_39_42_ge_163` | Thm 3, elem. $3^{2k}$ ($k=2$) | 162 | $R(B_{39}, B_{42}) \ge 163$ | **Zero-Dirichlet exact ($= 163$)** |
| `ramsey_k3_59_62_ge_243` | Thm 3, partial-spread $q=11$ | 242 | $R(B_{59}, B_{62}) \ge 243$ | **Partial-spread exact ($= 243$)** |
| `ramsey_k3_179_182_ge_723` | Thm 3, partial-spread $q=19$ | 722 | $R(B_{179}, B_{182}) \ge 723$ | **Dirichlet $19 \bmod 28$ ($= 723$)** |
| `ramsey_k5_58_63_ge_243` | Thm 4, univ. $q=11, k=5$ | 242 | $R(B_{58}, B_{63}) \ge 243$ | **1st infinite $k=5$ ($\le 244$)** |
| `ramsey_k7_57_64_ge_243` | Thm 4, univ. $q=11, k=7$ | 242 | $R(B_{57}, B_{64}) \ge 243$ | **1st infinite $k=7$ ($\le 244$)** |
| `ramsey_k2_21_23_ge_89` | Thm 4, 8-blk Szekeres $Q=23$ | 88 | $R(B_{21}, B_{23}) \ge 89$ | **1st $23 \bmod 72$ exact ($= 89$)** |
| `ramsey_k2_77_79_ge_313` | Thm 4, 8-blk Szekeres $Q=79$ | 312 | $R(B_{77}, B_{79}) \ge 313$ | **Disjoint non-conf. ($= 313$)** |
| `ramsey_even_k2_20_22_ge_85` | Thm 5, even-$n$ ECB ($n=22$) | 84 | $R(B_{20}, B_{22}) \ge 85$ | **New exact even-$n$ ($= 85$)** |
| `ramsey_even_k2_22_24_ge_93` | Thm 5, even-$n$ ECB ($n=24$) | 92 | $R(B_{22}, B_{24}) \ge 93$ | **New exact even-$n$ ($= 93$)** |
| `ramsey_even_k2_24_26_ge_101` | Thm 5, even-$n$ ECB ($n=26$) | 100 | $R(B_{24}, B_{26}) \ge 101$ | **New exact even-$n$ ($= 101$)** |
| `ramsey_even_k2_26_28_ge_109` | Thm 5, even-$n$ ECB ($n=28$) | 108 | $R(B_{26}, B_{28}) \ge 109$ | **New exact even-$n$ ($= 109$)** |
| `ramsey_even_k2_28_30_ge_117` | Thm 5, Paley-fixed ($q=29$) | 116 | $R(B_{28}, B_{30}) \ge 117$ | **New exact even-$n$ ($= 117$)** |

### 3. Rebuilding the Typst PDF
```bash
typst compile paper.typ paper.pdf
```

## Repository Layout

| File | Description |
|---|---|
| `paper.typ` / `paper.pdf` | Publication-grade Typst manuscript and compiled PDF |
| `paper.tex` / `refs.bib` | Matching arXiv-ready LaTeX source (`math.CO`) and BibTeX references |
| `verify.py` | Zero-dependency Python verifier (Theorems 1–6 symbolic proofs + 76 raw full-$\binom{V}{2}$ bitset audits up to $V = 1{,}458$) |
| `lean/` | Standalone Lean 4.33.1 + Mathlib package (9 modules, 3,884 LOC: 7 general + 16 concrete pure-kernel certificates) |
| `LITERATURE_REVIEW.md` | Primary-source literature audit through Nov 2026 |

## Methodology & Disclosure
The constructions and obstructions in Theorems 1–6, their symbolic proofs, and the Lean 4.33.1 proof certificates were developed with assistance from a multi-agent AI research workflow (Gemini 4 Neon) and subsequently verified independently by exact symbolic algebra, raw full-matrix Python verification, and official Lean 4.33.1 kernel checking with standard axioms only.
