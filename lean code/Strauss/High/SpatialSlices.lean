module

public import Strauss.High.LimitTrace
public import Strauss.Weak.SpatialTrace
public import Strauss.Weak.TestDerivatives
public import PDE.Analysis.Integration.CompactByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spatial differentiation on a fixed forward slice, including the boundary t = 0. -/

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

theorem slice_contDiff (hw : ContDiffOn ℝ 1 w (forwardDomain n)) (ht : 0 ≤ t) :
    ContDiff ℝ 1 (fun x => w (t,x)) :=
  hw.comp_contDiff ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ht)

theorem slice_fderiv (hw : ContDiffOn ℝ 1 w (forwardDomain n)) (ht : 0 ≤ t)
    (x v : Space n) : fderiv ℝ (fun y => w (t,y)) x v = forwardD (0,v) w (t,x) := by
  have hd := (hw.differentiableOn one_ne_zero (t,x) ht).hasFDerivWithinAt
  have h := hd.comp_hasFDerivAt x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
    (Eventually.of_forall fun _ => ht)
  exact congrArg (fun L : Space n →L[ℝ] ℝ => L v) h.fderiv

theorem IsSupersolution.spatial_pairing (hw : IsSupersolution p r w)
    (ht : 0 ≤ t) (i : Fin n) (φ : SpatialTest n) :
    (∫ x, w (t,x) * Weak.spatialDeriv i φ x) =
      -(∫ x, forwardD (coordinateVector i.succ) w (t,x) * φ x) := by
  have hc : ContDiffOn ℝ 1 w (forwardDomain n) := hw.regular.of_le (by norm_num)
  have hk : HasCompactSupport (fun x => w (t,x)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Space n) (t+r)) ?_
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun h => hx (hw.cone _ ht x h)
  have h := PDE.Analysis.integral_mul_fderiv_eq_neg (μ := volume)
    (EuclideanSpace.single i 1) (slice_contDiff hc ht) (φ.contDiff.of_le (by simp)) hk
  simp only [Weak.spatialDeriv_apply, slice_fderiv hc ht] at h ⊢
  exact h

end Strauss.High.Grid
end
