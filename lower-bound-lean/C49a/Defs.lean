module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real


@[expose] public section

namespace C49aSunflower

def IsThreeSunflower {n : ℕ} (A B C : Finset (Fin n)) : Prop :=
  A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ A ∩ B = A ∩ C ∧ A ∩ B = B ∩ C

def IsThreeSunflowerFree {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ¬ IsThreeSunflower A B C

noncomputable def maxSunflowerFree (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ F : Finset (Finset (Fin n)), IsThreeSunflowerFree F ∧ F.card = k}

noncomputable def sunflowerCapacity : ℝ :=
  Filter.limsup (fun n : ℕ => (maxSunflowerFree n : ℝ) ^ ((n : ℝ)⁻¹)) Filter.atTop

noncomputable def transferPerronRoot : ℝ :=
  ((26417 : ℝ) + 26417 +
    Real.sqrt (((26417 : ℝ) - 26417) ^ 2 +
      4 * (16008 : ℝ) * 36634)) / 2

noncomputable def recordBound : ℝ :=
  (1570428740017865 : ℝ) / (10 ^ 15 : ℝ)

end C49aSunflower
