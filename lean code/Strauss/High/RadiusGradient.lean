module

public import Strauss.High.RegularRadius
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The derivative of the regularized radius, including x = 0. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {l : ℝ}

theorem regRadius_diff (hl : 0 < l) (x : Space n) :
    DifferentiableAt ℝ (regRadius l) x := by
  have h : DifferentiableAt ℝ (fun y : Space n => l^2 + ‖y‖^2) x :=
    (differentiableAt_const (l^2)).add ((contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero x)
  exact h.sqrt (show l^2 + ‖x‖^2 ≠ 0 by positivity)

theorem regRadius_partial (hl : 0 < l) (i : Fin n) (x : Space n) :
    PDE.partialDeriv i (regRadius l) x = x i / regRadius l x := by
  have hd := ((hasDerivAt_id' (‖x‖^2)).const_add (l^2)).sqrt
    (show l^2 + ‖x‖^2 ≠ 0 by positivity)
  unfold regRadius
  rw [EuclideanLaplacian.partialDeriv_comp_norm_sq i hd.differentiableAt, hd.deriv]
  ring

theorem regRadius_gradient (hl : 0 < l) (x : Space n) :
    ‖fderiv ℝ (regRadius l) x‖ ≤ 1 := by
  have hr := regRadius_pos hl x
  have he : ‖fderiv ℝ (regRadius l) x‖ ^ 2 = ‖x‖^2 / regRadius l x ^ 2 := by
    rw [PDE.norm_fderiv_sq_eq_sum_partialDeriv_sq (regRadius_diff hl x),
      EuclideanSpace.real_norm_sq_eq]
    simp only [regRadius_partial hl, div_pow, Finset.sum_div]
  have hu : ‖fderiv ℝ (regRadius l) x‖ ^ 2 ≤ 1 := he.trans_le
    ((div_le_one (sq_pos_of_pos hr)).mpr (pow_le_pow_left₀ (norm_nonneg _) (regRadius_ge hl x).2 2))
  nlinarith

theorem regRadius_partial_le (hl : 0 < l) (i : Fin n) (x : Space n) :
    |PDE.partialDeriv i (regRadius l) x| ≤ 1 := by
  rw [regRadius_partial hl, abs_div, abs_of_pos (regRadius_pos hl x)]
  exact (div_le_one (regRadius_pos hl x)).mpr
    ((show |x i| ≤ ‖x‖ from PiLp.norm_apply_le x i).trans (regRadius_ge hl x).2)

end Strauss.High.Grid
end
