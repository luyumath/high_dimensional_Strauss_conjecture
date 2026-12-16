module

public import Strauss.High.ProfileBounds
public import PDE.FDeriv.PartialDeriv.DilationFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The rescaled spatial functions in Section 3.3 (3). -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {B κ R l : ℝ}

def scaledU (a l : ℝ) (x : Space n) : ℝ := l^(-a) * profileU (l⁻¹ • x)

def scaledP (a B R l : ℝ) (x : Space n) : ℝ :=
  l^(-a) * (profileH (l⁻¹ • x) + B * (l^2/R^2) * profileS (l⁻¹ • x))

theorem scaledP_smooth (a B R l : ℝ) : ContDiff ℝ ∞ (scaledP (n := n) a B R l) :=
  contDiff_const.mul
    ((profileH_smooth.add (contDiff_const.mul profileS_smooth)).comp
      (contDiff_id.const_smul l⁻¹))

theorem scaledU_pos (hl : 0 < l) (a : ℝ) (x : Space n) : 0 < scaledU a l x :=
  mul_pos (Real.rpow_pos_of_pos hl _) (radialPower_pos _ _)

theorem scaledS_eq (hl : 0 < l) (B R : ℝ) (x : Space n) :
    B * (l^2/R^2) * profileS (l⁻¹ • x) =
      B * ((l^2 + ‖x‖^2)/R^2) * profileU (l⁻¹ • x) := by
  rw [profileS_eq, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hl).le]
  rw [show B * (l^2/R^2) * ((1 + (l⁻¹*‖x‖)^2) * profileU (l⁻¹ • x)) =
    B * (l^2 * (1 + (l⁻¹*‖x‖)^2)/R^2) * profileU (l⁻¹ • x) by ring]
  rw [show l^2 * (1 + (l⁻¹*‖x‖)^2) = l^2 + ‖x‖^2 by field_simp]

theorem scaledS_coeff_le (hB : 0 < B) (hκ : 5*B*κ^2 ≤ 1)
    (hR : 0 < R) (hl : 0 < l) (hsmall : l ≤ κ*R)
    {x : Space n} (hx : ‖x‖ ≤ 2*κ*R) :
    B * ((l^2 + ‖x‖^2)/R^2) ≤ 1 := by
  rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hR)]
  calc
    _ ≤ B * ((κ*R)^2 + (2*κ*R)^2) := mul_le_mul_of_nonneg_left
      (add_le_add (pow_le_pow_left₀ hl.le hsmall 2) (pow_le_pow_left₀ (norm_nonneg _) hx 2))
      hB.le
    _ = 5*B*κ^2*R^2 := by ring
    _ ≤ 1*R^2 := mul_le_mul_of_nonneg_right hκ (sq_nonneg _)

end Strauss.High.Grid
end
