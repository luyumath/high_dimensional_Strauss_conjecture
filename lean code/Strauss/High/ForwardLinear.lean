module

public import Strauss.High.ForwardDerivative
import PDE.DistributionTheory.TestFunction.Derivative.Commutation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Addition and restriction to the forward half-space for two successive derivatives. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {w u : ℝ × Space n → ℝ} {z : ℝ × Space n} {p t r : ℝ}

theorem forwardD_congr (v : ℝ × Space n) (h : EqOn w u (forwardDomain n)) :
    EqOn (forwardD v w) (forwardD v u) (forwardDomain n) := by
  intro z hz
  unfold forwardD
  rw [fderivWithin_congr' h hz]

theorem forwardD_add (hw : ContDiffOn ℝ 1 w (forwardDomain n))
    (hu : ContDiffOn ℝ 1 u (forwardDomain n)) (v : ℝ × Space n) :
    EqOn (forwardD v (w+u)) (forwardD v w + forwardD v u) (forwardDomain n) := by
  intro z hz
  unfold forwardD
  rw [fderivWithin_add (forward_unique n z hz)
    (hw.differentiableOn one_ne_zero z hz) (hu.differentiableOn one_ne_zero z hz)]
  rfl

theorem forwardD_twice_add (hw : ContDiffOn ℝ 2 w (forwardDomain n))
    (hu : ContDiffOn ℝ 2 u (forwardDomain n)) (v : ℝ × Space n) :
    EqOn (forwardD v (forwardD v (w+u)))
      (forwardD v (forwardD v w) + forwardD v (forwardD v u)) (forwardDomain n) :=
  (forwardD_congr v (forwardD_add (hw.of_le (by norm_num)) (hu.of_le (by norm_num)) v)).trans
    (forwardD_add (forwardD_c1 hw v) (forwardD_c1 hu v) v)

theorem forwardD_test (ψ : SpacetimeTest n) (v : ℝ × Space n) :
    EqOn (forwardD v ψ) (⇑(TestFunction.lineDerivCLM ℝ v ψ : SpacetimeTest n))
      (forwardDomain n) := by
  intro z hz
  rw [forwardD, fderivWithin_eq_fderiv (forward_unique n z hz)
    (ψ.contDiff.differentiable (by simp) z), TestFunction.lineDerivCLM_apply_eq_fderiv]

theorem forwardD_twice_test (ψ : SpacetimeTest n) (v : ℝ × Space n) :
    EqOn (forwardD v (forwardD v ψ))
      (⇑(TestFunction.lineDerivCLM ℝ v (TestFunction.lineDerivCLM ℝ v ψ : SpacetimeTest n) : SpacetimeTest n))
      (forwardDomain n) :=
  (forwardD_congr v (forwardD_test ψ v)).trans (forwardD_test _ v)

end Strauss.High.Grid
end
