module

public import Strauss.High.SpatialProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact Laplacians of U, H₀ and S. All subtractions in the exponents take place in ℝ. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ}

theorem profileH_smooth : ContDiff ℝ ∞ (profileH (n := n)) :=
  (radialPower_smooth ((n : ℝ)-2)).sub
    (contDiff_const.mul (radialPower_smooth ((n : ℝ)-1)))

theorem profileS_smooth : ContDiff ℝ ∞ (profileS (n := n)) :=
  radialPower_smooth ((n : ℝ)-4)

theorem profileU_laplacian (y : Space n) :
    -PDE.laplacian profileU y = (n : ℝ)*(n-2) * radialPower ((n : ℝ)+2) y := by
  unfold profileU
  rw [radialPower_laplacian, show (n : ℝ)-2+4 = n+2 by ring]
  ring

theorem radialPower_pred_laplacian (y : Space n) :
    -PDE.laplacian (radialPower ((n : ℝ)-1)) y =
      ((n : ℝ)-1) * (n - ‖y‖^2) * radialPower ((n : ℝ)+3) y := by
  rw [radialPower_laplacian, show (n : ℝ)-1+4 = n+3 by ring]
  ring

theorem profileH_laplacian (y : Space n) :
    -PDE.laplacian profileH y =
      ((n : ℝ)*(n-2) * Real.sqrt (1 + ‖y‖^2) - (n-1)/2 * (n - ‖y‖^2)) *
        radialPower ((n : ℝ)+3) y := by
  have hU : ContDiff ℝ 2 (profileU (n := n)) :=
    (radialPower_smooth ((n : ℝ)-2)).of_le (by norm_num)
  have hV : ContDiff ℝ 2 (fun x : Space n => 1/2 * radialPower ((n : ℝ)-1) x) :=
    (contDiff_const.mul (radialPower_smooth ((n : ℝ)-1))).of_le (by norm_num)
  unfold profileH
  rw [PDE.laplacian_sub _ _ y hU.contDiffAt hV.contDiffAt, PDE.laplacian_const_smul]
  have hu := profileU_laplacian y
  rw [radialPower_shift_one ((n : ℝ)+2), show (n : ℝ)+2+1 = n+3 by ring] at hu
  linarith only [hu, radialPower_pred_laplacian y]

theorem profileS_laplacian (y : Space n) :
    -PDE.laplacian profileS y =
      ((n : ℝ)-4) * (n + 2 * ‖y‖^2) * radialPower n y := by
  unfold profileS
  rw [radialPower_laplacian, show (n : ℝ)-4+4 = n by ring]
  ring

end Strauss.High.Grid
end
