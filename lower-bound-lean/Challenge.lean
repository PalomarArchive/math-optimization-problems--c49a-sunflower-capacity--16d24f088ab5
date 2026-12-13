module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Palomar Challenge: Lower Bound `C_49a > 1.570428740017865` on the Erdős–Szemerédi `3`-Sunflower-Free Capacity

Exact canonical definitions matching `teorth/optimizationproblems` `constants/49a.md`:
- Three distinct sets `A, B, C ⊆ Fin n` form a `3`-sunflower (Δ-system) if
  `A ∩ B = A ∩ C = B ∩ C`.
- A family `F` of subsets of `Fin n` is `3`-sunflower-free if it contains no `3`-sunflower.
- `maxSunflowerFree n` is the maximum cardinality `f(n)` of a `3`-sunflower-free family
  `F ⊆ 2^(Fin n)`.
- `sunflowerCapacity` is the Erdős–Szemerédi `3`-sunflower-free capacity
  `C_49a = μ_3^S = limsup_{n → ∞} f(n)^(1/n)`.

Principal theorem (`C49aSunflower.c49a_sunflower_lower_bound`):
1. `transferPerronRoot ^ (1 / 24) ≤ sunflowerCapacity`, where `transferPerronRoot` is the exact
   Perron root `ρ(M) = 26417 + √586437072` of the `2 × 2` opposite-port transfer matrix
   `M = [[26417, 16008], [36634, 26417]]` of a `26`-point Sperner strongly `3`-sunflower-free
   two-port block (`105,476` sets built from an `8`-point `27`-set hemi-icosahedral host `X`,
   two copies of the `11`-point `121`-set quadratic-residue family `H` on `ℤ/11ℤ`, and `6 + 6`
   empty-pendant augmentation sets `E₁, E₂`).
2. `recordBound < sunflowerCapacity`, where `recordBound = 1570428740017865 / 10^15`.
3. Eventual finite-dimensional exceedance: for all sufficiently large `n : ℕ`,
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

/-- Exact Perron root `ρ(M)` of the `2 × 2` opposite-port transfer matrix
`M = [[26417, 16008], [36634, 26417]]`. -/
noncomputable def transferPerronRoot : ℝ :=
  ((26417 : ℝ) + 26417 +
    Real.sqrt (((26417 : ℝ) - 26417) ^ 2 +
      4 * (16008 : ℝ) * 36634)) / 2

/-- Certified rational lower bound `1570428740017865 / 10^15`. -/
noncomputable def recordBound : ℝ :=
  (1570428740017865 : ℝ) / (10 ^ 15 : ℝ)

/-- Principal Palomar theorem for `teorth/optimizationproblems` constant `C_49a`:
exact Perron-root lower bound, strict rational lower bound `> 1.570428740017865`,
and eventual finite-dimensional exceedance `recordBound ^ n < f(n)`. -/
theorem c49a_sunflower_lower_bound :
    transferPerronRoot ^ ((24 : ℝ)⁻¹) ≤ sunflowerCapacity ∧
    recordBound < sunflowerCapacity ∧
    ∀ᶠ n : ℕ in Filter.atTop, recordBound ^ n < (maxSunflowerFree n : ℝ) := by
  sorry

end C49aSunflower
