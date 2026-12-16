module

public import Strauss.High.WeakTimeLimit
public import Strauss.Weak.Curve
public import Strauss.Weak.CurveRep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The strong convergence in Section 4.1 and the single measurable representative in Lemma 1.A2. -/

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

variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (q p hp))]

structure CorrectionSequence.ConvergesTo (u : Weak.SolutionCurve n p (q p hp)) : Prop where
  position : ∀ T : ℝ,
    TendstoUniformlyOn (fun j => sliceLp p (s.value j)) u.inLp atTop (Icc 0 T)
  positionQ : ∀ T : ℝ,
    TendstoUniformlyOn (fun j => sliceLp (q p hp) (s.value j)) u.inLq atTop (Icc 0 T)
  first : ∀ T : ℝ, TendstoUniformlyOn
    (fun j => sliceLp (q p hp) (forwardD (coordinateVector 0) (s.value j)))
    u.velocity atTop (Icc 0 T)
  spatial : ∀ (i : Fin n) (T : ℝ), TendstoUniformlyOn
    (fun j => sliceLp (q p hp) (forwardD (coordinateVector i.succ) (s.value j)))
    (u.gradient i) atTop (Icc 0 T)

theorem CorrectionSequence.regular_limit [NeZero n]
    (hσ : 0 < σ) (hC : 0 < C) (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1) :
    ∃ u : Weak.SolutionCurve n p (q p hp), s.ConvergesTo u ∧ u.Regular ∧ u.Supported r := by
  obtain ⟨u,v,D,hu,hv,hD,hconv,he⟩ := s.limits_agree hσ hC hθ hθ'
  obtain ⟨U,hm,hU⟩ := Weak.curveRep n p hp.le u hu
  let z : Weak.SolutionCurve n p (q p hp) := ⟨U,u,v,D 0,fun i => D i.succ⟩
  have hvU : Weak.RepresentsOn (q p hp) time v U :=
    fun t ht => (hU t ht).trans (he t ht)
  refine ⟨z, ⟨fun T => (hconv T).1,fun T => (hconv T).2.1,
    fun T => (hconv T).2.2 0,fun i T => (hconv T).2.2 i.succ⟩,
    ⟨hm,hU,hvU,hu,hv,hD 0,fun i => hD i.succ,?_,?_⟩,?_⟩
  · intro i t ht
    have ht' : t ∈ Icc 0 t := ⟨ht,le_rfl⟩
    exact s.limit_spatial ht i ((hconv t).2.1.tendsto_at ht')
      (((hconv t).2.2 i.succ).tendsto_at ht')
  · intro t ht
    exact s.limit_integral ht (hD 0) (hconv t).2.1 ((hconv t).2.2 0)
  · intro t ht
    exact s.limit_support ht ((hconv t).1.tendsto_at (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩))

end Strauss.High.Grid
end
