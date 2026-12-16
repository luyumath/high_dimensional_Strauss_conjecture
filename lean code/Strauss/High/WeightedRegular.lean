module

public import Strauss.High.WeightedIdentities
public import Strauss.High.LimitData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single jointly measurable representative and the complete regularity and data conditions. -/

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
variable {T : ℝ}
variable {d e : ℝ} {v : ℝ × Space n} {N J : ℕ}
variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (q p hp))]
variable {u : Weak.SolutionCurve n p (q p hp)} {ε : ℝ} {f g : SpatialTest n}

section
variable (s : WeightedCorrectionSequence p hp W r σ c C w₀)
structure WeightedCorrectionSequence.ConvergesTo (u : Weak.SolutionCurve n p (q p hp)) : Prop where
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

theorem WeightedCorrectionSequence.ConvergesTo.hasData {s : WeightedCorrectionSequence p hp W r σ c C w₀}
    (hl : s.ConvergesTo u) (hf : ∀ x, w₀ (0,x) = ε * f x)
    (hg : ∀ x, derivWithin (fun t => w₀ (t,x)) time 0 = ε * g x) :
    u.HasData ε f g := by
  have h0 : (0 : ℝ) ∈ Icc 0 0 := ⟨le_rfl,le_rfl⟩
  exact ⟨(s.limit_initial ((hl.position 0).tendsto_at h0)).trans (Eventually.of_forall hf),
    (s.limit_initial ((hl.positionQ 0).tendsto_at h0)).trans (Eventually.of_forall hf),
    (s.limit_velocity ((hl.first 0).tendsto_at h0)).trans (Eventually.of_forall hg)⟩
end

variable (s : WeightedCorrectionSequence p hp (weight a b) r σ c C w₀)
theorem WeightedCorrectionSequence.regular_limit [NeZero n]
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hσ : 0 < σ) (hC : 0 < C) (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1) :
    ∃ u : Weak.SolutionCurve n p (q p hp), s.ConvergesTo u ∧ u.Regular ∧ u.Supported r := by
  obtain ⟨u,v,D,hu,hv,hD,hconv,he⟩ := s.limits_agree ha hb hσ hC hθ hθ'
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

theorem WeightedCorrectionSequence.limit_with_data [NeZero n]
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hσ : 0 < σ) (hC : 0 < C) (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (hf : ∀ x, w₀ (0,x) = ε * f x)
    (hg : ∀ x, derivWithin (fun t => w₀ (t,x)) time 0 = ε * g x) :
    ∃ z : Weak.SolutionCurve n p (q p hp), s.ConvergesTo z ∧ z.Regular ∧
      z.Supported r ∧ z.HasData ε f g ∧ ContDiffOn ℝ 1 z.inLq time ∧
      EqOn (derivWithin z.inLq time) z.velocity time ∧
      (fun x : Space n => derivWithin z.inLq time 0 x) =ᵐ[volume] fun x => ε * g x := by
  obtain ⟨z,hl,hr,hs⟩ := s.regular_limit ha hb hσ hC hθ hθ'
  have hd := hl.hasData hf hg
  exact ⟨z,hl,hr,hs,hd,hr.timeDeriv.1,hr.timeDeriv.2,hr.initial_velocity hd⟩

end Strauss.High.Grid
end
