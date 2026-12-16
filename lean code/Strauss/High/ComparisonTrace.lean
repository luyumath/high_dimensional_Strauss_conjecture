module

public import Strauss.High.ForwardWave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Restriction of the full Hessian to the forward half-space, also at t = 0. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem forwardD_linear {U : ℝ × Space n → F} (hU : Differentiable ℝ U)
    (A : F →L[ℝ] ℝ) (v : ℝ × Space n) :
    EqOn (forwardD v (A ∘ U)) (fun z => A (fderiv ℝ U z v)) (forwardDomain n) := by
  intro z hz
  rw [forwardD, fderivWithin_eq_fderiv (forward_unique n z hz)
    (A.differentiableAt.comp z (hU z)), fderiv_comp z A.differentiableAt (hU z), A.fderiv]
  rfl

theorem forwardD_twice_re {U : ℝ × Space n → ℂ} (hU : ContDiff ℝ 2 U)
    (v : ℝ × Space n) :
    EqOn (forwardD v (forwardD v (Complex.reCLM ∘ U)))
      (fun z => (fderiv ℝ (fderiv ℝ U) z v v).re) (forwardDomain n) := by
  have h₁ := forwardD_linear (hU.differentiable (by norm_num)) Complex.reCLM v
  have h₂ := (hU.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  exact (forwardD_congr v h₁).trans
    (forwardD_linear h₂ (Complex.reCLM.comp (ContinuousLinearMap.apply ℝ ℂ v)) v)

end Strauss.High.Grid
end
