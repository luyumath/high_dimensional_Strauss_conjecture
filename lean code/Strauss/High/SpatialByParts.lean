module

public import Strauss.High.ErrorPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spatial integration by parts on each time slice. Only the test needs compact support. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p r t σ θ c C : ℝ} {j : ℕ}
variable {w₀ w E : ℝ × Space n → ℝ}
variable {hp : 1 < p} (s : CorrectionSequence p hp r σ c C w₀)
variable {T : ℝ}
variable {d e : ℝ} {v : ℝ × Space n} {N J : ℕ}
variable {ε D B A : ℝ}
variable {V : ℝ × Space n → ℝ}
variable {u : Weak.SolutionCurve n p (q p hp)}
variable {W U : ℝ × Space n → ℝ}
variable {wseq : ℕ → ℝ × Space n → ℝ}
variable {ψ : SpacetimeTest n} {f g : SpatialTest n}


theorem shift_partial (hw : ContDiffOn ℝ 1 w (forwardDomain n)) (ht : 0 ≤ t)
    (i : Fin n) (ψ : SpacetimeTest n) :
    (∫ x, w (t,x) * Weak.dx i ψ (t,x)) =
      -(∫ x, forwardD (0,EuclideanSpace.single i 1) w (t,x) * ψ (t,x)) := by
  have hψ : ContDiff ℝ 1 (fun x => ψ (t,x)) :=
    slice_contDiff (ψ.contDiff.contDiffOn.of_le (by simp)) ht
  have h := PDE.Analysis.integral_mul_fderiv_eq_neg (μ := volume)
    (EuclideanSpace.single i 1) hψ (slice_contDiff hw ht) (test_slice ψ t).2
  rw [← neg_eq_iff_eq_neg]
  simp only [Weak.dx_apply, slice_fderiv hw ht] at h ⊢
  simpa only [mul_comm] using h.symm

theorem shift_second_partial (hw : ContDiffOn ℝ 2 w (forwardDomain n)) (ht : 0 ≤ t)
    (i : Fin n) (ψ : SpacetimeTest n) :
    (∫ x, w (t,x) * Weak.dx i (Weak.dx i ψ) (t,x)) =
      ∫ x, forwardD (0,EuclideanSpace.single i 1)
        (forwardD (0,EuclideanSpace.single i 1) w) (t,x) * ψ (t,x) := by
  rw [shift_partial (hw.of_le (by norm_num)) ht i (Weak.dx i ψ),
    shift_partial (forwardD_c1 hw _) ht i ψ,neg_neg]

theorem slice_test_integrable (hw : ContinuousOn w (forwardDomain n)) (ht : 0 ≤ t)
    (ψ : SpacetimeTest n) : Integrable (fun x => w (t,x) * ψ (t,x)) :=
  ((slice_cont hw ht).mul (test_slice ψ t).1).integrable_of_hasCompactSupport
    ((test_slice ψ t).2.mul_left (f := fun x => w (t,x)))

end Strauss.High.Grid
end
