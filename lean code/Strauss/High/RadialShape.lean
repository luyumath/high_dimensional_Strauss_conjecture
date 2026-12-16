module

public import Strauss.High.RegularRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact expansion of Pλ in powers of the regularized radius. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {l R κ B a : ℝ}

def radialShape (d l B R r : ℝ) :=
  r^(2-d) - l/2 * r^(1-d) + B/R^2 * r^(4-d)

theorem scaledU_radius (hl : 0 < l) (a : ℝ) (x : Space n) :
    scaledU a l x = l^((n : ℝ)-2-a) * regRadius l x ^ (2-(n : ℝ)) := by
  rw [scaledU, profileU, scaled_radialPower hl, neg_sub]

theorem scaledP_radius (hl : 0 < l) (a B R : ℝ) (x : Space n) :
    scaledP a B R l x =
      l^((n : ℝ)-2-a) * radialShape n l B R (regRadius l x) := by
  have hu : l^(-a) * profileU (l⁻¹ • x) =
      l^((n : ℝ)-2-a) * regRadius l x ^ (2-(n : ℝ)) := scaledU_radius hl a x
  have hv := scaled_radialPower hl a ((n : ℝ)-1) x
  rw [neg_sub, show (n : ℝ)-1-a = (n : ℝ)-2-a+1 by ring, Real.rpow_add_one hl.ne'] at hv
  have hr : regRadius l x ^ (4-(n : ℝ)) =
      regRadius l x ^ (2-(n : ℝ)) * (l^2+‖x‖^2) := by
    rw [show 4-(n : ℝ) = 2-(n : ℝ)+2 by ring, Real.rpow_add (regRadius_pos hl x),
      Real.rpow_two, regRadius_sq]
  rw [scaledP, scaledS_eq hl, profileH, radialShape, hr,
    mul_add, mul_sub, mul_left_comm (l^(-a)) (1/2 : ℝ),
    mul_left_comm (l^(-a)) (B * ((l^2 + ‖x‖^2)/R^2)), hu, hv]
  ring

end Strauss.High.Grid
end
