module

public import Strauss.High.WeightedNext
public import Strauss.High.AdmissibleStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A correction of a weighted supersolution and the invariants for iteration. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
open scoped Classical
variable {n : ℕ} {p L R t M c C σ δ r : ℝ} {s : Finset (Index n)} {x : Space n}
variable {ι : Type*} {I : Finset ι}
variable {W w w₀ : ℝ × Space n → ℝ} {K : Set (ℝ × Space n)} {h : SpacetimeTest n}
variable {hp : 1 < p} {a b θ : ℝ} {j : ℕ}

theorem classical_weighted_correction (hn : 11 ≤ n) (hp : pConf n (by omega) < p) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ 0 < cOne p c / 4 ∧ cOne p c / 4 < 1 ∧
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ (r : ℝ) (w : ℝ × Space n → ℝ), IsWeightedSupersolution p r (weight a b) w →
    ∀ (σ : ℝ) (K : Set (ℝ × Space n)), 0 < σ → IsCompact K → K ⊆ positive (weightedExcess p (weight a b) w) →
    ∃ (R : ℝ) (h : SpacetimeTest n),
      WeightedReduction p (one_lt_of_pConf_lt hp) (weight a b) σ c C (weightedExcess p (weight a b) w) w K R h ∧
      IsWeightedSupersolution p r (weight a b) (w+⇑h) ∧
      (∀ x, (w+⇑h) (0,x) = w (0,x) ∧
        derivWithin (fun s => (w+⇑h) (s,x)) time 0 = derivWithin (fun s => w (s,x)) time 0) ∧
      (∀ t ≥ 0, ∀ x, weightedExcess p (weight a b) w (t,x)/2 ≤ weightedExcess p (weight a b) (w+⇑h) (t,x)) ∧
      maxMass (total (weightedExcess p (weight a b) (w+⇑h))) ≤ (1-cOne p c/4)*maxMass (total (weightedExcess p (weight a b) w)) := by
  obtain ⟨c,C,hc,hC,ht,ht',hr⟩ := single_weighted_correction hn hp
  refine ⟨c,C,hc,hC,ht,ht',?_⟩
  intro a b ha hb r w hw σ K hσ hK hk
  have hp₁ := one_lt_of_pConf_lt hp
  obtain ⟨R,h,hstep⟩ := hr a b ha hb (weightedExcess p (weight a b) w) w r (weightedExcess_continuous hp₁ (isWeight_weight n ha hb) hw.regular)
    hw.regular.continuousOn (hw.outside hp₁) hw.pos hw.initial hw.tail σ K hσ hK hk
  exact ⟨R,h,hstep,hstep.next hw,hstep.traces hw,
    fun _ ht₀ x => hstep.excess_half hw ht₀ x,hstep.excess_decay hw⟩

structure WeightedAdmissibleStep (p r : ℝ) (W : ℝ × Space n → ℝ) (θ : ℝ) (w₀ : ℝ × Space n → ℝ) (j : ℕ)
    (w : ℝ × Space n → ℝ) : Prop where
  upper : IsWeightedSupersolution p r W w
  traces : ∀ x, w (0,x) = w₀ (0,x) ∧
    derivWithin (fun s => w (s,x)) time 0 = derivWithin (fun s => w₀ (s,x)) time 0
  floor : ∀ t ≥ 0, ∀ x, (2 : ℝ)^(-(j : ℝ)) * weightedExcess p W w₀ (t,x) ≤ weightedExcess p W w (t,x)
  bound : maxMass (total (weightedExcess p W w)) ≤ (1-θ)^j * maxMass (total (weightedExcess p W w₀))

theorem WeightedAdmissibleStep.start (hw : IsWeightedSupersolution p r W w₀) (θ : ℝ) :
    WeightedAdmissibleStep p r W θ w₀ 0 w₀ := by
  refine ⟨hw, fun _ => ⟨rfl,rfl⟩, ?_, ?_⟩
  · intro t _ x
    simp
  · simp

theorem WeightedAdmissibleStep.advance {u : ℝ × Space n → ℝ}
    (hw : WeightedAdmissibleStep p r W θ w₀ j w) (hθ : θ < 1)
    (hu : IsWeightedSupersolution p r W u) (htr : ∀ x, u (0,x) = w (0,x) ∧
      derivWithin (fun s => u (s,x)) time 0 = derivWithin (fun s => w (s,x)) time 0)
    (half : ∀ t ≥ 0, ∀ x, weightedExcess p W w (t,x)/2 ≤ weightedExcess p W u (t,x))
    (decay : maxMass (total (weightedExcess p W u)) ≤ (1-θ)*maxMass (total (weightedExcess p W w))) :
    WeightedAdmissibleStep p r W θ w₀ (j+1) u := by
  refine ⟨hu, ?_, ?_, ?_⟩
  · intro x
    exact ⟨(htr x).1.trans (hw.traces x).1, (htr x).2.trans (hw.traces x).2⟩
  · intro t ht x
    rw [dyadic_step]
    exact (div_le_div_of_nonneg_right (hw.floor t ht x) zero_le_two).trans (half t ht x)
  · rw [pow_succ', mul_assoc]
    exact decay.trans (mul_le_mul_of_nonneg_left hw.bound (sub_nonneg.mpr hθ.le))

end Strauss.High.Grid
end
