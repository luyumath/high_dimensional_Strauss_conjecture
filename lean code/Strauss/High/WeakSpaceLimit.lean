module

public import Strauss.High.SpatialSlices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integration by parts, expressed on the two Lq classes, then passed to their strong limits. -/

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

theorem CorrectionSequence.spatial_at (ht : 0 ≤ t) (i : Fin n) (j : ℕ) (d : ℝ) :
    Weak.HasSpatialDerivative i (sliceLp d (s.value j) t)
      (sliceLp d (forwardD (coordinateVector i.succ) (s.value j)) t) := by
  intro φ
  have hleft := integral_congr_ae ((s.value_ae ht d j).mul
    (EventuallyEq.rfl (f := ⇑(Weak.spatialDeriv i φ))))
  have hright := integral_congr_ae ((s.derivative_ae (coordinateVector i.succ) ht d j).mul
    (EventuallyEq.rfl (f := ⇑φ)))
  exact hleft.trans (((s.valid j).upper.spatial_pairing ht i φ).trans
    (congrArg Neg.neg hright.symm))

theorem CorrectionSequence.limit_spatial [Fact (1 ≤ ENNReal.ofReal (q p hp))]
    {u v : Lp ℝ (ENNReal.ofReal (q p hp)) (volume : Measure (Space n))}
    (ht : 0 ≤ t) (i : Fin n)
    (hu : Tendsto (fun j => sliceLp (q p hp) (s.value j) t) atTop (𝓝 u))
    (hv : Tendsto
      (fun j => sliceLp (q p hp) (forwardD (coordinateVector i.succ) (s.value j)) t)
      atTop (𝓝 v)) : Weak.HasSpatialDerivative i u v :=
  Weak.HasSpatialDerivative.of_tendsto (q_bounds hp).1.le i
    (fun j => s.spatial_at ht i j (q p hp)) hu hv

end Strauss.High.Grid
end
