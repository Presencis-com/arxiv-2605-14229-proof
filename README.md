# Proof of arXiv:2605.14229 Problem 7: Linear multiplicity rulers attain the greedy gap lower bound

A complete, self-contained Lean 4 proof of Problem 7 from arXiv:2605.14229 (FormalConjectures/Arxiv/2605.14229/LinearMultiplicityRulers.lean, lm_diameter_attains_gap_bound). For every integer n >= 1, the proof constructs an explicit n-mark linear multiplicity ruler starting at 0 whose diameter exactly attains the greedy gap lower bound, where every positive difference d occurs at most d - 1 times.

## Verification Details

- **Main declaration:** `Arxiv260514229.lm_diameter_attains_gap_bound`
- **Challenge module:** `ChallengeArxiv260514229.lean`
- **Solution module:** `SolutionArxiv260514229.lean` (implementation in `PresencisProofs/Arxiv260514229.lean`)
- **Comparator config:** `comparator.json`
- **Lean / Mathlib toolchain:** `leanprover/lean4:v4.36.0` / Mathlib `v4.36.0`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` only (`0` `sorry`, `0` `native_decide`)
- **License:** Apache-2.0 — Scott Brown (Presencis Ltd)

## Building Locally

```bash
lake exe cache get
lake build
```
