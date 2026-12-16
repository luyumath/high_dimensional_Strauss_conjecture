module

public import Strauss.High.WeightedContinuous
public import Strauss.High.SameLimit
public import Strauss.High.LimitTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Identification at each time and persistence of support and both initial traces. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
open scoped Classical
variable {n : ℕ} {p L R t M c C σ δ r : ℝ} {x : Space n}
variable {ι : Type*} {I : Finset ι}
variable {W w w₀ : ℝ × Space n → ℝ} {K : Set (ℝ × Space n)} {h : SpacetimeTest n}
variable {hp : 1 < p} {a b θ : ℝ} {j : ℕ}
variable {T : ℝ} (s : WeightedCorrectionSequence p hp W r σ c C w₀)
variable {d e : ℝ} {v : ℝ × Space n} {N J : ℕ}

theorem WeightedCorrectionSequence.limit_support [Fact (1 ≤ ENNReal.ofReal p)]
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

theorem WeightedCorrectionSequence.limit_initial [Fact (1 ≤ ENNReal.ofReal d)]
    {u : Lp ℝ (ENNReal.ofReal d) (volume : Measure (Space n))}
    (hu : Tendsto (fun j => sliceLp d (s.value j) 0) atTop (𝓝 u)) :
    ⇑u =ᵐ[volume] fun x => w₀ (0,x) := by
  apply ae_eq_of_common_trace hu
  intro j
  exact (s.value_ae le_rfl d j).trans
    (Eventually.of_forall fun x => ((s.valid j).traces x).1)

theorem WeightedCorrectionSequence.limit_velocity [Fact (1 ≤ ENNReal.ofReal d)]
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

section
variable (u₀ : WeightedCorrectionSequence p hp (weight a b) r σ c C w₀)
variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (q p hp))]

theorem WeightedCorrectionSequence.limits_agree [NeZero n]
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hσ : 0 < σ) (hC : 0 < C) (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1) :
    ∃ (u : ℝ → Lp ℝ (ENNReal.ofReal p) (volume : Measure (Space n)))
      (v : ℝ → Lp ℝ (ENNReal.ofReal (q p hp)) (volume : Measure (Space n)))
      (D : Fin (n+1) → ℝ → Lp ℝ (ENNReal.ofReal (q p hp)) (volume : Measure (Space n))),
      ContinuousOn u time ∧ ContinuousOn v time ∧ (∀ i, ContinuousOn (D i) time) ∧
      (∀ T : ℝ, TendstoUniformlyOn (fun j => sliceLp p (u₀.value j)) u atTop (Icc 0 T) ∧
        TendstoUniformlyOn (fun j => sliceLp (q p hp) (u₀.value j)) v atTop (Icc 0 T) ∧
        ∀ i : Fin (n+1), TendstoUniformlyOn
          (fun j => sliceLp (q p hp) (forwardD (coordinateVector i) (u₀.value j)))
          (D i) atTop (Icc 0 T)) ∧
      ∀ t : ℝ, 0 ≤ t → ⇑(u t) =ᵐ[volume] ⇑(v t) := by
  obtain ⟨u,v,D,hu,hv,hD,hconv⟩ := u₀.continuous_limits ha hb hσ hC hθ hθ'
  refine ⟨u,v,D,hu,hv,hD,hconv,?_⟩
  intro t ht
  have ht' : t ∈ Icc 0 t := ⟨ht,le_rfl⟩
  exact ae_eq_of_local_L1 ((hconv t).1.tendsto_at ht') ((hconv t).2.1.tendsto_at ht')
    (fun j => (u₀.value_ae ht p j).trans (u₀.value_ae ht (q p hp) j).symm)
end

end Strauss.High.Grid
end
