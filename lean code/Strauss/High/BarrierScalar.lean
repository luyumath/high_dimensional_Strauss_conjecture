module

public import Strauss.High.BarrierCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scalar profile as a function of the squared radius or the squared shifted time. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {a t d : ℝ}

def shiftedPower (a d u : ℝ) : ℝ := (u+d)^(-(a+3)/2)

theorem shiftedPower_smooth (a : ℝ) (hd : 0 < t+d) :
    ContDiffAt ℝ 2 (shiftedPower a d) t :=
  (contDiffAt_id.add contDiffAt_const).rpow_const_of_ne hd.ne'

theorem shiftedPower_deriv (a : ℝ) (hd : 0 < t+d) :
    deriv (shiftedPower a d) t = (-(a+3)/2)*(shiftedPower a d t/(t+d)) := by
  unfold shiftedPower
  rw [deriv_comp_add_const (fun u : ℝ => u^(-(a+3)/2)), Real.deriv_rpow_const,
    Real.rpow_sub_one hd.ne']

theorem shiftedPower_two (a : ℝ) (hd : 0 < t+d) :
    deriv (deriv (shiftedPower a d)) t =
      (a+3)*(a+5)/4 * (shiftedPower a d t/(t+d)^2) := by
  unfold shiftedPower
  rw [deriv_two_add_const (fun u : ℝ => u^(-(a+3)/2)), deriv_two_rpow _ hd]
  field_simp
  ring

theorem squaredPower_smooth (a : ℝ) (hd : 0 < t^2+d) :
    ContDiffAt ℝ 2 (fun u : ℝ => shiftedPower a d (u^2)) t :=
  (shiftedPower_smooth a hd).comp (f := fun u : ℝ => u^2) t (contDiffAt_id.pow 2)

theorem squaredPower_deriv (a : ℝ) (hd : 0 < t^2+d) :
    deriv (fun u : ℝ => shiftedPower a d (u^2)) t =
      -(a+3)*t/(t^2+d) * shiftedPower a d (t^2) := by
  change deriv (shiftedPower a d ∘ (fun u : ℝ => u^2)) t = _
  rw [deriv_comp (h := fun u : ℝ => u^2) t ((shiftedPower_smooth a hd).differentiableAt (by norm_num))
    (differentiableAt_id.pow 2), shiftedPower_deriv a hd, deriv_pow_field]
  norm_num
  ring

theorem squaredPower_two (a : ℝ) (hd : 0 < t^2+d) :
    deriv (deriv (fun u : ℝ => shiftedPower a d (u^2))) t =
      (a+3)*shiftedPower a d (t^2) * (-1/(t^2+d)+(a+5)*t^2/(t^2+d)^2) := by
  rw [deriv_two_square (shiftedPower_smooth a hd), shiftedPower_deriv a hd,
    shiftedPower_two a hd]
  ring

end Strauss.High.Grid
end
