module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Palomar Challenge: Lower Bound `C_49a > 1.571634061627` on the Erdős–Szemerédi `3`-Sunflower-Free Capacity

Exact canonical definitions matching `teorth/optimizationproblems` `constants/49a.md`:
- Three distinct sets `A, B, C ⊆ Fin n` form a `3`-sunflower (Δ-system) if
  `A ∩ B = A ∩ C = B ∩ C`.
- A family `F` of subsets of `Fin n` is `3`-sunflower-free if it contains no `3`-sunflower.
- `maxSunflowerFree n` is the maximum cardinality `f(n)` of a `3`-sunflower-free family
  `F ⊆ 2^(Fin n)`.
- `sunflowerCapacity` is the Erdős–Szemerédi `3`-sunflower-free capacity
  `C_49a = μ_3^S = limsup_{n → ∞} f(n)^(1/n)`.

Principal theorem (`C49aSunflower.c49a_sunflower_lower_bound`):
1. `recordBound < sunflowerCapacity`, where `recordBound = 1571634061627 / 10^12`.
2. Eventual finite-dimensional exceedance: for all sufficiently large `n : ℕ`,
   `recordBound ^ n < (maxSunflowerFree n : ℝ)`.
-/

@[expose] public section

namespace C49aSunflower

/-- Three subsets `A, B, C` of `Fin n` form a `3`-sunflower (Δ-system) if they are pairwise
distinct and all three pairwise intersections coincide. -/
def IsThreeSunflower {n : ℕ} (A B C : Finset (Fin n)) : Prop :=
  A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ A ∩ B = A ∩ C ∧ A ∩ B = B ∩ C

/-- A family `F` of subsets of `Fin n` is `3`-sunflower-free if it contains no `3`-sunflower. -/
def IsThreeSunflowerFree {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ¬ IsThreeSunflower A B C

/-- `maxSunflowerFree n` is the maximum cardinality `f(n)` of a `3`-sunflower-free family of
subsets of `Fin n`. -/
noncomputable def maxSunflowerFree (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ F : Finset (Finset (Fin n)), IsThreeSunflowerFree F ∧ F.card = k}

/-- The Erdős–Szemerédi `3`-sunflower-free capacity
`C_49a = μ_3^S = limsup_{n → ∞} f(n)^(1/n)`. -/
noncomputable def sunflowerCapacity : ℝ :=
  Filter.limsup (fun n : ℕ => (maxSunflowerFree n : ℝ) ^ ((n : ℝ)⁻¹)) Filter.atTop

/-- Certified rational lower bound `1571634061627 / 10^12`. -/
noncomputable def recordBound : ℝ :=
  (1571634061627 : ℝ) / (10 ^ 12 : ℝ)

/-- Principal Palomar theorem for `teorth/optimizationproblems` constant `C_49a`:
strict rational lower bound `> 1.571634061627` and eventual finite-dimensional exceedance
`recordBound ^ n < f(n)`. -/
theorem c49a_sunflower_lower_bound :
    recordBound < sunflowerCapacity ∧
    ∀ᶠ n : ℕ in Filter.atTop, recordBound ^ n < (maxSunflowerFree n : ℝ) := by
  sorry

end C49aSunflower
