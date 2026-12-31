# Erdős Problem 902 — Upper, Lower, and Exact Bounds for Schütte Tournaments (Lean 4)

## 1. Mathematical Statement

This repository provides a unified Lean 4 / Mathlib formalization of three classical theorems on $f(n)$, the minimum number of vertices of a tournament with Schütte's property $S_n$, from `FormalConjectures/ErdosProblems/902.lean`:

1. `Erdos902.erdos_902.variants.szekeres_f_three`: $f(3) = 19$ (Szekeres–Szekeres 1965).
2. `Erdos902.erdos_902.variants.szekeres_lower`: $\exists c > 0$, $c \cdot n \cdot 2^n \le f(n)$ for all sufficiently large $n$ (`∀ᶠ n in atTop`) (Szekeres–Szekeres 1965).
3. `Erdos902.erdos_902.variants.erdos_upper`: $\forall \varepsilon > 0$, $f(n) \le (\log 2 + \varepsilon) n^2 2^n$ for all sufficiently large $n$ (`∀ᶠ n in atTop`) (Erdős 1963).

## 2. Background and Significance

Erdős Problem 902 asks to estimate $f(n)$, the least order of a tournament in which every $n$-element vertex subset is dominated by an outside vertex. Together, Erdős's (1963) probabilistic upper bound and the Szekeres–Szekeres (1965) lower bound and exact evaluation $f(3) = 19$ bracket $f(n)$ between $\Omega(n 2^n)$ and $(1+o(1))(\log 2) n^2 2^n$. All three theorems share `Digraph.IsTournament`, `Erdos902.HasPropertyS`, and `Erdos902.f`.

## 3. Scope and Limitations

This repository formalizes the three known classical results listed above (all `EXACT` matches to upstream). Asymptotic bounds hold for all sufficiently large $n$ (`∀ᶠ n in atTop`). It does not resolve the open asymptotic gap between $n 2^n$ and $n^2 2^n$.

## 4. Proof Overview

- `Solution/Defs.lean`: Shared definitions `Digraph.IsTournament`, `Erdos902.HasPropertyS`, and `Erdos902.f`.
- `Solution/Szekeres.lean`: Constructs the 19-vertex Paley tournament $QR_{19}$ for $f(3) \le 19$, proves $f(3) \ge 19$, and establishes the inductive lower bound $f(n) \gg n 2^n$.
- `Solution/UpperBound.lean`: Formalizes Erdős's (1963) probabilistic counting argument showing $f(n) \le (\log 2 + \varepsilon) n^2 2^n$ eventually.

## 5. Formalization Contributions

- Formalization of 3 known theorems from `FormalConjectures/ErdosProblems/902.lean` in Lean 4.36.0 / Mathlib within a single cohesive package sharing unified definitions in `Solution/Defs.lean`.
- Zero `sorry` in `Solution` (`Challenge.lean` intentionally retains `sorry` placeholders for comparator verification) and dependence strictly on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## 6. Relationship to Prior Work

Consolidates the following prior standalone repositories (pinned to their exact commit SHAs) prior to Palomar registration:

- [https://github.com/dumbjack/erdos-902-szekeres-lean/tree/5720a507252bf6776123ffe857ecc39bc2845151](https://github.com/dumbjack/erdos-902-szekeres-lean/tree/5720a507252bf6776123ffe857ecc39bc2845151) — Consolidated into unified repository erdos-902-tournaments-lean.
- [https://github.com/dumbjack/erdos-902-upper-bound-lean/tree/44c15b2626d47a820d2f40efa5c6598d2c894b11](https://github.com/dumbjack/erdos-902-upper-bound-lean/tree/44c15b2626d47a820d2f40efa5c6598d2c894b11) — Consolidated into unified repository erdos-902-tournaments-lean.

## 7. Upstream Alignment

All target theorems are verified against `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/902.lean` at commit `384a0d0e79b08027ae992a3feda8fa75c794806a`):

| Theorem | Upstream Source | Alignment | Proof Status |
| --- | --- | --- | --- |
| `Erdos902.erdos_902.variants.szekeres_f_three` | `FormalConjectures/ErdosProblems/902.lean` (`384a0d0e79`) | `EXACT` | `0 sorry` |
| `Erdos902.erdos_902.variants.szekeres_lower` | `FormalConjectures/ErdosProblems/902.lean` (`384a0d0e79`) | `EXACT` | `0 sorry` |
| `Erdos902.erdos_902.variants.erdos_upper` | `FormalConjectures/ErdosProblems/902.lean` (`384a0d0e79`) | `EXACT` | `0 sorry` |

## 8. Verification

- Local build: `lake build Challenge Solution` passes with 0 errors and 0 warnings (`0 sorry` in `Solution`; `Challenge.lean` intentionally retains `sorry` placeholders for comparator verification).
- Standalone re-compilation (`lake env lean -o`), `#print axioms` (`[propext, Classical.choice, Quot.sound]` only), and `Challenge.lean <-> Solution.lean` `pp.all` parity checks all pass.
- Official Palomar Preflight: triggered via `.github/workflows/palomar-preflight.yml` (pending official verification upon push to `main`).

## 9. Reproduction

- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`leanprover-community/mathlib4`)

```bash
lake build Challenge Solution
```

## 10. Authorship and AI Disclosure

- **Author & Responsible Maintainer**: 洪浩淼 (Hong Haomiao) (`dumbjack`)

Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction.

## 11. References and License

- Esther Szekeres, George Szekeres, *On a problem of Schütte and Erdős*, The Mathematical Gazette, Vol. 49, No. 369 (1965), pp. 290–293. Proves the general lower bound f(n) ≥ (n + 2)·2^(n - 1) - 1 (formalized as Erdos902.erdos_902.variants.szekeres_lower) and the exact value f(3) = 19 via the 19-vertex Paley tournament (formalized as Erdos902.erdos_902.variants.szekeres_f_three). Target theorems in this unified bundle: Erdos902.erdos_902.variants.szekeres_f_three, Erdos902.erdos_902.variants.szekeres_lower, Erdos902.erdos_902.variants.erdos_upper.
- Paul Erdős, *On a problem in graph theory*, The Mathematical Gazette, Vol. 47, No. 361 (1963), pp. 220–223. Introduces Schütte's tournament problem f(n) and proves existence of a tournament with property S_n for every n via counting.
- Paul Erdős, *On a problem in graph theory*, The Mathematical Gazette 47 (1963), pp. 220–223. Proves the probabilistic upper bound Erdos902.erdos_902.variants.erdos_upper for Schütte tournaments.
- **google-deepmind/formal-conjectures (FormalConjectures/ErdosProblems/902.lean)**: https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/ErdosProblems/902.lean. Source of target statements: Erdos902.erdos_902.variants.szekeres_f_three, Erdos902.erdos_902.variants.szekeres_lower, Erdos902.erdos_902.variants.erdos_upper.
- **License**: Apache-2.0 (`LICENSE`). Upstream problem statements and vendored definitions retain their original Apache-2.0 copyright notice (`The Formal Conjectures Authors`).
