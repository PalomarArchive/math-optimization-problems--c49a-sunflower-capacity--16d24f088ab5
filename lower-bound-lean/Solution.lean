module

public import C49a.Proof

/-!
# Palomar Solution: Lower Bound `C_49a > 1.571634061627` on the Erdős–Szemerédi `3`-Sunflower-Free Capacity

Proves `C49aSunflower.c49a_sunflower_lower_bound` from the 10-state, 15-bit finite-state
strongly `3`-sunflower-free automaton verified in `C49a.Proof`.
-/

@[expose] public section

namespace C49aSunflower

theorem c49a_sunflower_lower_bound :
    recordBound < sunflowerCapacity ∧
    ∀ᶠ n : ℕ in Filter.atTop, recordBound ^ n < (maxSunflowerFree n : ℝ) :=
  C49aSunflower.Proof.c49a_sunflower_lower_bound

end C49aSunflower
