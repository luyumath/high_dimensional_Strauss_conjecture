module

public import Strauss.High.UniformPrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass the time primitive to the limit on each interval with a common initial time. -/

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

theorem CorrectionSequence.limit_integral [Fact (1 ≤ ENNReal.ofReal d)]
    {u v : ℝ → Lp ℝ (ENNReal.ofReal d) (volume : Measure (Space n))}
    (ht : 0 ≤ t) (hv : ContinuousOn v time)
    (hu : TendstoUniformlyOn (fun j => sliceLp d (s.value j)) u atTop (Icc 0 t))
    (hD : TendstoUniformlyOn
      (fun j => sliceLp d (forwardD (coordinateVector 0) (s.value j))) v atTop (Icc 0 t)) :
    u t = u 0 + ∫ x in (0 : ℝ)..t, v x := by
  have hI := primitive_uniform ht
    (fun j => (s.valid j).upper.derivative_curve (d := d) (coordinateVector 0) t)
    (hv.mono Icc_subset_Ici_self) hD
  have ht' : t ∈ Icc 0 t := ⟨ht,le_rfl⟩
  have hz : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl,ht⟩
  have hlim := (hu.tendsto_at hz).add (hI.tendsto_at ht')
  exact tendsto_nhds_unique (hu.tendsto_at ht')
    (hlim.congr' (Eventually.of_forall fun j =>
      ((s.valid j).upper.time_formula (d := d) ht).symm))

end Strauss.High.Grid
end
