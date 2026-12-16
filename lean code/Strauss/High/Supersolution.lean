module

public import Strauss.High.ExcessSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Preservation of all hypotheses for each nonnegative correction. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {w u : ℝ × Space n → ℝ} {z : ℝ × Space n} {p t r : ℝ}
variable {hp : 1 < p} {σ c C R : ℝ} {K : Set (ℝ × Space n)} {h : SpacetimeTest n}

/-- The assumptions on w in the reduction proposition. -/
structure IsSupersolution (p r : ℝ) (w : ℝ × Space n → ℝ) : Prop where
  regular : ContDiffOn ℝ 2 w (forwardDomain n)
  cone : ∀ t ≥ 0, ∀ x, t+r < ‖x‖ → w (t,x) = 0
  pos : ∀ t ≥ 0, ∀ x, 0 ≤ excess p w (t,x)
  initial : ∀ x, excess p w (0,x) = 0
  tail : Tendsto (weighted (total (excess p w))) atTop (𝓝 0)

theorem IsSupersolution.outside (hw : IsSupersolution p r w) (hp : 1 < p) :
    ∀ t ≥ 0, ∀ x, t+r < ‖x‖ → excess p w (t,x) = 0 :=
  fun _ ht x hx => excess_outside hp hw.cone ht x hx

theorem Reduction.excess_half (step : Reduction p hp σ c C (excess p w) w K R h)
    (hw : IsSupersolution p r w) (ht : 0 ≤ t) (x : Space n) :
    excess p w (t,x)/2 ≤ excess p (w+⇑h) (t,x) := by
  rw [excess_add_patch p hw.regular h (show (t,x) ∈ forwardDomain n from ht)]
  exact step.half t ht x

theorem Reduction.excess_decay (step : Reduction p hp σ c C (excess p w) w K R h)
    (hw : IsSupersolution p r w) :
    maxMass (total (excess p (w+⇑h))) ≤ (1-cOne p c/4)*maxMass (total (excess p w)) :=
  (maxMass_total_congr (excess_add_patch p hw.regular h)).trans_le step.decay

theorem Reduction.traces (step : Reduction p hp σ c C (excess p w) w K R h)
    (hw : IsSupersolution p r w) (x : Space n) :
    (w+⇑h) (0,x) = w (0,x) ∧
    derivWithin (fun s => (w+⇑h) (s,x)) time 0 = derivWithin (fun s => w (s,x)) time 0 := by
  have h₁ : ContDiffOn ℝ 1 w (forwardDomain n) := hw.regular.of_le (by norm_num)
  have h₂ : ContDiffOn ℝ 1 (⇑h) (forwardDomain n) := (h.contDiff.of_le (by simp)).contDiffOn
  have hz : (0,x) ∈ forwardDomain n := le_refl (0 : ℝ)
  obtain ⟨ha,hb⟩ := step.initial x
  refine ⟨by rw [Pi.add_apply,ha,add_zero],?_⟩
  refine (forwardD_initial (w := w + ⇑h) (h₁.add h₂) x).symm.trans
    (Eq.trans ?_ (forwardD_initial h₁ x))
  rw [forwardD_add h₁ h₂ (1,0) hz, Pi.add_apply, forwardD_test h (1,0) hz]
  exact (congrArg (forwardD (1,0) w (0,x) + ·) hb).trans (add_zero _)

theorem Reduction.next (step : Reduction p hp σ c C (excess p w) w K R h)
    (hw : IsSupersolution p r w) : IsSupersolution p r (w+⇑h) := by
  have he := excess_add_patch p hw.regular h
  refine ⟨hw.regular.add (h.contDiff.of_le (by norm_num)).contDiffOn, ?_, ?_, ?_,
    mass_tail_congr he.symm (update_tail p w h hw.tail)⟩
  · intro t ht x hx
    have hz := hw.outside hp t ht x hx
    have hzero : (t,x) ∉ tsupport h :=
      fun hs => (show 0 < excess p w (t,x) from (step.supp hs).2).ne' hz
    rw [Pi.add_apply,hw.cone t ht x hx,(patch_vanish h hzero).1,add_zero]
  · intro t ht x
    exact (div_nonneg (hw.pos t ht x) zero_le_two).trans (step.excess_half hw ht x)
  · intro x
    exact (he (show (0,x) ∈ forwardDomain n from (le_refl (0 : ℝ)))).trans (update_zero w step.supp (hw.initial x))

end Strauss.High.Grid
end
