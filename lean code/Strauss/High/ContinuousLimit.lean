module

public import Strauss.High.UniformIteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Continuous limits on the time half-line from uniform Cauchy bounds on each compact interval. -/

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

theorem continuous_limit_on_time {V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    (f : ℕ → ℝ → V) (hf : ∀ j T, ContinuousOn (f j) (Icc 0 T))
    (hc : ∀ T : ℝ, UniformCauchySeqOn f atTop (Icc 0 T)) :
    ∃ u : ℝ → V, ContinuousOn u time ∧
      ∀ T : ℝ, TendstoUniformlyOn f u atTop (Icc 0 T) := by
  let u (t : ℝ) := limUnder atTop fun j => f j t
  have hu (T : ℝ) : TendstoUniformlyOn f u atTop (Icc 0 T) :=
    (hc T).tendstoUniformlyOn_of_tendsto fun t ht => ((hc T).cauchySeq ht).tendsto_limUnder
  refine ⟨u, ?_, hu⟩
  intro t ht
  have h := (hu (t+1)).continuousOn (Frequently.of_forall fun j => hf j (t+1))
  have hlt : t < t + 1 := lt_add_of_pos_right t zero_lt_one
  apply (h t ⟨ht,hlt.le⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlt)]
    with a ha ha'
  exact ⟨ha,ha'.le⟩

variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (q p hp))]

theorem CorrectionSequence.continuous_limits [NeZero n]
    (hσ : 0 < σ) (hC : 0 < C) (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1) :
    ∃ (u : ℝ → Lp ℝ (ENNReal.ofReal p) (volume : Measure (Space n)))
      (v : ℝ → Lp ℝ (ENNReal.ofReal (q p hp)) (volume : Measure (Space n)))
      (D : Fin (n+1) → ℝ → Lp ℝ (ENNReal.ofReal (q p hp)) (volume : Measure (Space n))),
      ContinuousOn u time ∧ ContinuousOn v time ∧ (∀ i, ContinuousOn (D i) time) ∧
      ∀ T : ℝ, TendstoUniformlyOn (fun j => sliceLp p (s.value j)) u atTop (Icc 0 T) ∧
        TendstoUniformlyOn (fun j => sliceLp (q p hp) (s.value j)) v atTop (Icc 0 T) ∧
        ∀ i : Fin (n+1), TendstoUniformlyOn
          (fun j => sliceLp (q p hp) (forwardD (coordinateVector i) (s.value j)))
          (D i) atTop (Icc 0 T) := by
  obtain ⟨u,hu,hup⟩ := continuous_limit_on_time _
    (fun j T => (s.valid j).upper.value_curve (d := p) T) (s.cauchy_p hσ hC hθ hθ')
  obtain ⟨v,hv,hvq⟩ := continuous_limit_on_time _
    (fun j T => (s.valid j).upper.value_curve (d := q p hp) T) (s.cauchy_q hσ hC hθ hθ')
  choose D hD hDq using fun i : Fin (n+1) => continuous_limit_on_time _
    (fun j T => (s.valid j).upper.derivative_curve (d := q p hp) (coordinateVector i) T)
    (s.cauchy_derivative hσ hC hθ hθ' i)
  exact ⟨u,v,D,hu,hv,hD,fun T => ⟨hup T,hvq T,fun i => hDq i T⟩⟩

end Strauss.High.Grid
end
