module

public import Strauss.High.ProfileLaplacian
public import Strauss.High.Indices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The spatial profiles U, H₀ and S in Section 3.3 (1). -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ}

def profileU (y : Space n) : ℝ := radialPower ((n : ℝ)-2) y

def profileH (y : Space n) : ℝ := profileU y - 1/2 * radialPower ((n : ℝ)-1) y

def profileS (y : Space n) : ℝ := radialPower ((n : ℝ)-4) y

theorem radialPower_pos (k : ℝ) (y : Space n) : 0 < radialPower k y :=
  Real.rpow_pos_of_pos (show 0 < 1 + ‖y‖^2 by positivity) _

theorem radialPower_anti {k l : ℝ} (hkl : k ≤ l) (y : Space n) :
    radialPower l y ≤ radialPower k y :=
  Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ 1 + ‖y‖^2 from le_add_of_nonneg_right (sq_nonneg _))
    (show -l/2 ≤ -k/2 by linarith)

theorem radialPower_shift_one (k : ℝ) (y : Space n) :
    radialPower k y = Real.sqrt (1 + ‖y‖^2) * radialPower (k+1) y := by
  have hy : 0 < 1 + ‖y‖^2 := by positivity
  unfold radialPower profile
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hy, show 1/2 + -(k+1)/2 = -k/2 by ring]

theorem profileH_bounds (y : Space n) : 1/2 * profileU y ≤ profileH y ∧ profileH y ≤ profileU y := by
  have h : radialPower ((n : ℝ)-1) y ≤ profileU y :=
    radialPower_anti (show (n : ℝ)-2 ≤ n-1 by linarith) y
  have h' := radialPower_pos ((n : ℝ)-1) y
  unfold profileH
  constructor <;> linarith

theorem profileS_eq (y : Space n) : profileS y = (1 + ‖y‖^2) * profileU y := by
  rw [profileS, radialPower_shift, show (n : ℝ)-4+2 = n-2 by ring, profileU]

theorem profileU_pow {p : ℝ} (hn : 11 ≤ n) (hp : pConf n (by omega) < p) (y : Space n) :
    profileU y ^ p ≤ radialPower ((n : ℝ)+1) y := by
  have hnp := dim_add_one_lt_mul_p hn hp
  unfold profileU radialPower profile
  have hy : 0 < 1 + ‖y‖^2 := by positivity
  rw [← Real.rpow_mul hy.le]
  exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _)) (by linarith)

end Strauss.High.Grid
end
