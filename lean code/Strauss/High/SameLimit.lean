module

public import Strauss.High.ContinuousLimit
public import Strauss.High.Reuse.BallRestriction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two spatial limits agree at every nonnegative time by uniqueness on finite balls. -/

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

theorem ae_eq_of_local_L1 {a b : ENNReal} [Fact (1 ≤ a)] [Fact (1 ≤ b)]
    {F : ℕ → Lp ℝ a (volume : Measure (Space n))}
    {G : ℕ → Lp ℝ b (volume : Measure (Space n))}
    {u : Lp ℝ a (volume : Measure (Space n))}
    {v : Lp ℝ b (volume : Measure (Space n))}
    (hF : Tendsto F atTop (𝓝 u)) (hG : Tendsto G atTop (𝓝 v))
    (he : ∀ j, ⇑(F j) =ᵐ[volume] ⇑(G j)) : ⇑u =ᵐ[volume] ⇑v := by
  have hball (K : Set (Space n)) (hK : volume K < ⊤) : ⇑u =ᵐ[volume.restrict K] ⇑v := by
    let A := Reuse.LpToL1RestrictCLM (𝕜 := ℝ) (F := ℝ) (p := a) (μ := volume) K hK
    let B := Reuse.LpToL1RestrictCLM (𝕜 := ℝ) (F := ℝ) (p := b) (μ := volume) K hK
    have hA (f : Lp ℝ a (volume : Measure (Space n))) : ⇑(A f) =ᵐ[volume.restrict K] ⇑f :=
      Reuse.LpToL1RestrictCLM_coeFn (𝕜 := ℝ) K hK f
    have hB (g : Lp ℝ b (volume : Measure (Space n))) : ⇑(B g) =ᵐ[volume.restrict K] ⇑g :=
      Reuse.LpToL1RestrictCLM_coeFn (𝕜 := ℝ) K hK g
    have hh (j : ℕ) : A (F j) = B (G j) :=
      by
        have hfg : ⇑(F j) =ᵐ[volume.restrict K] ⇑(G j) := ae_restrict_of_ae (he j)
        exact Lp.ext ((hA (F j)).trans (hfg.trans (hB (G j)).symm))
    have h₁ : Tendsto (fun j => A (F j)) atTop (𝓝 (A u)) := (A.continuous.tendsto u).comp hF
    have h₂ : Tendsto (fun j => B (G j)) atTop (𝓝 (B v)) := (B.continuous.tendsto v).comp hG
    have hEq : A u = B v := tendsto_nhds_unique (h₁.congr' (Eventually.of_forall hh)) h₂
    have hv := hB v
    rw [← hEq] at hv
    exact (hA u).symm.trans hv
  have h := (ae_eq_restrict_iUnion_iff (μ := volume)
    (fun k : ℕ => ball (0 : Space n) (k : ℝ)) (⇑u) (⇑v)).2 fun _ =>
      hball _ measure_ball_lt_top
  simpa only [Metric.iUnion_ball_nat, Measure.restrict_univ] using h

variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (q p hp))]

theorem CorrectionSequence.limits_agree [NeZero n]
    (hσ : 0 < σ) (hC : 0 < C) (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1) :
    ∃ (u : ℝ → Lp ℝ (ENNReal.ofReal p) (volume : Measure (Space n)))
      (v : ℝ → Lp ℝ (ENNReal.ofReal (q p hp)) (volume : Measure (Space n)))
      (D : Fin (n+1) → ℝ → Lp ℝ (ENNReal.ofReal (q p hp)) (volume : Measure (Space n))),
      ContinuousOn u time ∧ ContinuousOn v time ∧ (∀ i, ContinuousOn (D i) time) ∧
      (∀ T : ℝ, TendstoUniformlyOn (fun j => sliceLp p (s.value j)) u atTop (Icc 0 T) ∧
        TendstoUniformlyOn (fun j => sliceLp (q p hp) (s.value j)) v atTop (Icc 0 T) ∧
        ∀ i : Fin (n+1), TendstoUniformlyOn
          (fun j => sliceLp (q p hp) (forwardD (coordinateVector i) (s.value j)))
          (D i) atTop (Icc 0 T)) ∧
      ∀ t : ℝ, 0 ≤ t → ⇑(u t) =ᵐ[volume] ⇑(v t) := by
  obtain ⟨u,v,D,hu,hv,hD,hconv⟩ := s.continuous_limits hσ hC hθ hθ'
  refine ⟨u,v,D,hu,hv,hD,hconv,?_⟩
  intro t ht
  have ht' : t ∈ Icc 0 t := ⟨ht,le_rfl⟩
  exact ae_eq_of_local_L1 ((hconv t).1.tendsto_at ht') ((hconv t).2.1.tendsto_at ht')
    (fun j => (s.value_ae ht p j).trans (s.value_ae ht (q p hp) j).symm)

end Strauss.High.Grid
end
