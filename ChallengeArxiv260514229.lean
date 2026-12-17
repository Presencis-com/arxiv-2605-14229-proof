module

public import Mathlib

@[expose] public section

/-!
# Challenge: arXiv:2605.14229, Problem 7 (Linear Multiplicity Rulers)

Matches `FormalConjectures/Arxiv/2605.14229/LinearMultiplicityRulers.lean`
(`Arxiv260514229.lm_diameter_attains_gap_bound`) verbatim.
-/

namespace Arxiv260514229

/-- Number of pairs of marks in `A` separated by `d`. -/
def differenceCount (A : Finset ℕ) (d : ℕ) : ℕ :=
  (A.filter fun x => x + d ∈ A).card

/-- Every positive difference `d` occurs at most `d - 1` times. -/
def IsLMRuler (A : Finset ℕ) : Prop :=
  ∀ d ∈ Finset.Icc 1 (A.sup id), differenceCount A d ≤ d - 1

/-- Sum of the first `n - 1` terms of the greedy multiset `(2, 3, 3, 4, 4, 4, ...)`. -/
def gapLowerBound (n : ℕ) : ℕ :=
  (((List.range n).flatMap fun i => List.replicate (i + 1) (i + 2)).take (n - 1)).sum

end Arxiv260514229

namespace Arxiv260514229

/-- For every `n ≥ 1`, there exists an `n`-mark linear multiplicity ruler starting at `0`
whose diameter attains `gapLowerBound n`. -/
theorem lm_diameter_attains_gap_bound :
    ∀ n : ℕ, 1 ≤ n → ∃ A : Finset ℕ,
      0 ∈ A ∧ A.card = n ∧ IsLMRuler A ∧ A.sup id = gapLowerBound n := by
  sorry

end Arxiv260514229
