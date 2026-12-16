module

public import Strauss.High.Comparison
public import Strauss.High.Indices
public import Strauss.Weak.Weights
public import TauCeti.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Logarithmic derivative bounds for the space-time weight in Section 6. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {a b p t s L R T σ τ w A B : ℝ}
variable {x y : Space n} {z z' : ℝ × Space n} {i : Index n}


theorem log_bracket_deriv (x : Space n) :
    HasFDerivAt (fun y : Space n => Real.log (bracket y))
      ((1+‖x‖^2)⁻¹ • innerSL ℝ x) x := by
  have hsq : HasFDerivAt (fun y : Space n => ‖y‖^2)
      ((2:ℝ) • innerSL ℝ x) x := by
    simpa [← Nat.cast_smul_eq_nsmul ℝ 2] using TauCeti.hasFDerivAt_norm_sq_sub 0 x
  have h := (((hsq.const_add 1).log (by dsimp; positivity)).const_mul (1/2 : ℝ))
  have he : (fun y : Space n => Real.log (bracket y)) =
      fun y : Space n => 1/2 * Real.log (1+‖y‖^2) := by
    funext y
    rw [bracket, Real.log_sqrt (by positivity)]
    ring
  rw [he]
  rw [smul_smul, smul_smul,
    show (1/2 : ℝ) * (1+‖x‖^2)⁻¹ * 2 = (1+‖x‖^2)⁻¹ by ring] at h
  exact h

theorem log_bracket_gradient (x : Space n) :
    ‖fderiv ℝ (fun y : Space n => Real.log (bracket y)) x‖ =
      ‖x‖ / (1+‖x‖^2) ∧ ‖x‖ / (1+‖x‖^2) ≤ 1/2 := by
  constructor
  · rw [(log_bracket_deriv x).fderiv, norm_smul, innerSL_apply_norm,
      Real.norm_of_nonneg (by positivity), div_eq_mul_inv, mul_comm]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (‖x‖-1)]

theorem log_time_deriv (ht : 0 ≤ t) :
    HasDerivAt (fun s : ℝ => Real.log (1+s)) (1/(1+t)) t ∧
      ‖1/(1+t)‖ ≤ 1 := by
  refine ⟨((hasDerivAt_id' t).const_add 1).log (by dsimp; positivity), ?_⟩
  rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  linarith

theorem log_bracket_diff (x y : Space n) :
    |Real.log (bracket x) - Real.log (bracket y)| ≤ 1/2 * dist x y := by
  have h := (convex_univ (𝕜 := ℝ) (E := Space n)).norm_image_sub_le_of_norm_fderiv_le
    (f := fun z => Real.log (bracket z)) (C := 1/2)
    (fun z _ => (log_bracket_deriv z).differentiableAt)
    (fun z _ => (log_bracket_gradient z).1.trans_le (log_bracket_gradient z).2)
    (mem_univ y) (mem_univ x)
  rw [dist_eq_norm]
  exact h

theorem log_time_diff (ht : 0 ≤ t) (hs : 0 ≤ s) :
    |Real.log (1+t) - Real.log (1+s)| ≤ dist t s := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := Ici (0 : ℝ))
    (f := fun r : ℝ => Real.log (1+r)) (C := 1)
    (fun _ h => (log_time_deriv h).1.differentiableAt)
    (fun _ h => (congrArg norm (log_time_deriv h).1.deriv).trans_le (log_time_deriv h).2)
    (convex_Ici (0:ℝ))
    (show s ∈ Ici (0:ℝ) from hs) (show t ∈ Ici (0:ℝ) from ht)
  rw [one_mul] at h
  rw [dist_eq_norm]
  exact h

end Strauss.High.Grid
end
