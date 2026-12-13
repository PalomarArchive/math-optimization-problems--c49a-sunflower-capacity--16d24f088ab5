module

public import C49a.Defs
import C49a.Asymptotics
import C49a.Block26


@[expose] public section

namespace C49aSunflower

open C49aSunflower.Asymptotics C49aSunflower.Block26

theorem c49a_sunflower_lower_bound :
    transferPerronRoot ^ ((24 : ℝ)⁻¹) ≤ sunflowerCapacity ∧
    recordBound < sunflowerCapacity ∧
    ∀ᶠ n : ℕ in Filter.atTop, recordBound ^ n < (maxSunflowerFree n : ℝ) :=
  targetStatement_of_block26 block26 card_block26Dom
    block26_port_00 block26_port_01 block26_port_10 block26_port_11

theorem transferPerronRoot_le_sunflowerCapacity :
    transferPerronRoot ^ ((24 : ℝ)⁻¹) ≤ sunflowerCapacity :=
  c49a_sunflower_lower_bound.1

theorem sunflowerCapacity_gt_recordBound :
    recordBound < sunflowerCapacity :=
  c49a_sunflower_lower_bound.2.1

theorem eventually_recordBound_pow_lt_maxSunflowerFree :
    ∀ᶠ n : ℕ in Filter.atTop, recordBound ^ n < (maxSunflowerFree n : ℝ) :=
  c49a_sunflower_lower_bound.2.2

end C49aSunflower
