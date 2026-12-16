module

public import Strauss.High.ScaledProfiles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparison with the scaled U and the exact Laplacian after dilation. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {B κ R l : ℝ}

theorem scaledP_lower (hl : 0 < l) (hB : 0 < B) (a R : ℝ) (x : Space n) :
    1/2 * scaledU a l x ≤ scaledP a B R l x := by
  have hs : 0 < profileS (l⁻¹ • x) := radialPower_pos _ _
  unfold scaledU scaledP
  rw [mul_left_comm (1/2 : ℝ)]
  exact mul_le_mul_of_nonneg_left
    ((profileH_bounds _).1.trans (le_add_of_nonneg_right (by positivity)))
    (Real.rpow_nonneg hl.le _)

theorem scaledP_upper (hB : 0 < B) (hκ : 5*B*κ^2 ≤ 1) (hR : 0 < R)
    (hl : 0 < l) (hsmall : l ≤ κ*R) {x : Space n} (hx : ‖x‖ ≤ 2*κ*R) (a : ℝ) :
    scaledP a B R l x ≤ 2 * scaledU a l x := by
  have hu : 0 < profileU (l⁻¹ • x) := radialPower_pos _ _
  have hs := mul_le_mul_of_nonneg_right (scaledS_coeff_le hB hκ hR hl hsmall hx) hu.le
  unfold scaledP scaledU
  rw [scaledS_eq hl, mul_left_comm (2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hl.le _)
  linarith only [hs, (profileH_bounds (l⁻¹ • x)).2]

theorem scaledP_laplacian (a B R l : ℝ) (x : Space n) :
    -PDE.laplacian (scaledP a B R l) x =
    l^(-a) * (l⁻¹)^2 * (-PDE.laplacian profileH (l⁻¹ • x) +
      B * (l^2/R^2) * (-PDE.laplacian profileS (l⁻¹ • x))) := by
  have hh : ContDiff ℝ 2 (profileH (n := n)) := profileH_smooth.of_le (by norm_num)
  have hs : ContDiff ℝ 2 (fun y : Space n => B * (l^2/R^2) * profileS y) :=
    contDiff_const.mul (profileS_smooth.of_le (by norm_num))
  unfold scaledP
  rw [PDE.laplacian_const_smul,
    PDE.laplacian_comp_smul (fun y : Space n => profileH y + B * (l^2/R^2) * profileS y),
    smul_eq_mul, PDE.laplacian_add _ _ _ hh.contDiffAt hs.contDiffAt, PDE.laplacian_const_smul]
  ring

end Strauss.High.Grid
end
