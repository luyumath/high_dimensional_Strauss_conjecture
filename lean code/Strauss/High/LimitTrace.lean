module

public import Strauss.High.SameLimit
public import PDE.Analysis.MeasureTheory.StabilizedLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The limit vanishes outside each closed forward ball. The initial trace is read at time zero. -/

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

theorem tendsto_slices {a : ENNReal} [Fact (1 ≤ a)]
    {F : ℕ → Lp ℝ a (volume : Measure (Space n))}
    {f : ℕ → Space n → ℝ} {u : Lp ℝ a (volume : Measure (Space n))}
    (hu : Tendsto F atTop (𝓝 u)) (he : ∀ j, ⇑(F j) =ᵐ[volume] f j) :
    Tendsto (fun j => eLpNorm (fun x => f j x - u x) a volume) atTop (𝓝 0) := by
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' F u).mp hu).congr' ?_
  exact Eventually.of_forall fun j => eLpNorm_congr_ae ((he j).sub EventuallyEq.rfl)

theorem CorrectionSequence.limit_support [Fact (1 ≤ ENNReal.ofReal p)]
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (Space n))}
    (ht : 0 ≤ t) (hu : Tendsto (fun j => sliceLp p (s.value j) t) atTop (𝓝 u)) :
    {x : Space n | t + r < ‖x‖}.indicator (u : Space n → ℝ) =ᵐ[volume] 0 := by
  have hK : MeasurableSet {x : Space n | t + r < ‖x‖} :=
    measurableSet_lt measurable_const measurable_norm
  have hu' := tendsto_slices hu (s.value_ae ht p)
  have hz := PDE.Analysis.ae_eq_of_tendsto_eLpNorm_of_eventually_eqOn (v := 0) hK
    (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)).ne' hu'
    (Eventually.of_forall fun j _ hx => (s.valid j).upper.cone t ht _ hx)
  filter_upwards [(ae_restrict_iff' hK).mp hz.symm] with x hx
  by_cases hx' : x ∈ {x : Space n | t + r < ‖x‖}
  · rw [Set.indicator_of_mem hx']
    exact hx hx'
  · rw [Set.indicator_of_notMem hx']
    rfl

theorem ae_eq_of_common_trace {a : ENNReal} [Fact (1 ≤ a)]
    {F : ℕ → Lp ℝ a (volume : Measure (Space n))}
    {f : Space n → ℝ} {u : Lp ℝ a (volume : Measure (Space n))}
    (hu : Tendsto F atTop (𝓝 u)) (hf : ∀ j, ⇑(F j) =ᵐ[volume] f) : ⇑u =ᵐ[volume] f := by
  have h : Tendsto F atTop (𝓝 (F 0)) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_)
    exact Lp.ext ((hf 0).trans (hf j).symm)
  rw [tendsto_nhds_unique hu h]
  exact hf 0

theorem CorrectionSequence.limit_initial [Fact (1 ≤ ENNReal.ofReal d)]
    {u : Lp ℝ (ENNReal.ofReal d) (volume : Measure (Space n))}
    (hu : Tendsto (fun j => sliceLp d (s.value j) 0) atTop (𝓝 u)) :
    ⇑u =ᵐ[volume] fun x => w₀ (0,x) := by
  apply ae_eq_of_common_trace hu
  intro j
  exact (s.value_ae le_rfl d j).trans
    (Eventually.of_forall fun x => ((s.valid j).traces x).1)

theorem CorrectionSequence.limit_velocity [Fact (1 ≤ ENNReal.ofReal d)]
    {v : Lp ℝ (ENNReal.ofReal d) (volume : Measure (Space n))}
    (hv : Tendsto (fun j => sliceLp d (forwardD (coordinateVector 0) (s.value j)) 0)
      atTop (𝓝 v)) : ⇑v =ᵐ[volume] fun x => derivWithin (fun t => w₀ (t,x)) time 0 := by
  apply ae_eq_of_common_trace hv
  intro j
  refine (s.derivative_ae (coordinateVector 0) le_rfl d j).trans ?_
  apply Eventually.of_forall
  intro x
  change forwardD (1,0) (s.value j) (0,x) = _
  exact (forwardD_initial ((s.valid j).upper.regular.of_le (by norm_num)) x).trans
    ((s.valid j).traces x).2

end Strauss.High.Grid
end
