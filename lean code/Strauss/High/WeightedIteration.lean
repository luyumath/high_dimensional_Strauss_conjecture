module

public import Strauss.High.WeightedAdmissible
public import Strauss.High.CorrectionSequence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The single weighted iteration on the full time half-line. -/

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

structure WeightedCorrectionSequence (p : ℝ) (hp : 1 < p) (W : ℝ × Space n → ℝ) (r σ c C : ℝ)
    (w₀ : ℝ × Space n → ℝ) where
  value : ℕ → ℝ × Space n → ℝ
  patch : ℕ → SpacetimeTest n
  radius : ℕ → ℝ
  start : value 0 = w₀
  add : ∀ j, value (j+1) = value j + ⇑(patch j)
  valid : ∀ j, WeightedAdmissibleStep p r W (cOne p c / 4) w₀ j (value j)
  control : ∀ j, WeightedReduction p hp W (iterationScale σ j) c C (weightedExcess p W (value j)) (value j)
    (levelRegion (weightedExcess p W w₀) j) (radius j) (patch j)

set_option maxHeartbeats 700000 in
theorem weighted_correction_sequence (hn : 11 ≤ n) (hp : pConf n (by omega) < p) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ 0 < cOne p c / 4 ∧ cOne p c / 4 < 1 ∧
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ (r : ℝ) (w₀ : ℝ × Space n → ℝ), IsWeightedSupersolution p r (weight a b) w₀ →
    ∀ σ : ℝ, 0 < σ → Nonempty (WeightedCorrectionSequence p (one_lt_of_pConf_lt hp) (weight a b) r σ c C w₀) := by
  obtain ⟨c,C,hc,hC,hθ,hθ',hstep⟩ := classical_weighted_correction hn hp
  refine ⟨c,C,hc,hC,hθ,hθ',?_⟩
  intro a b ha hb r w₀ hw₀ σ hσ
  have hp₁ := one_lt_of_pConf_lt hp
  let A := fun j : ℕ => {w // WeightedAdmissibleStep p r (weight a b) (cOne p c / 4) w₀ j w}
  have hK := levelRegion_compact (weightedExcess_continuous hp₁ (isWeight_weight n ha hb) hw₀.regular) (hw₀.outside hp₁)
  have step (j : ℕ) (v : A j) : ∃ (R : ℝ) (h : SpacetimeTest n) (z : A (j+1)),
      z.val = v.val + ⇑h ∧ WeightedReduction p hp₁ (weight a b) (iterationScale σ j) c C (weightedExcess p (weight a b) v.val)
        v.val (levelRegion (weightedExcess p (weight a b) w₀) j) R h := by
    obtain ⟨R,h,hs,hu,ht,hf,hd⟩ := hstep a b ha hb r v.val v.property.upper (iterationScale σ j) _
      (iterationScale_bounds hσ j).1 (hK j) (levelRegion_positive v.property.floor)
    exact ⟨R,h,⟨v.val + ⇑h,v.property.advance hθ' hu ht hf hd⟩,rfl,hs⟩
  choose size corr nextState hs using step
  let u : ∀ j, A j := Nat.rec (motive := A) ⟨w₀,WeightedAdmissibleStep.start hw₀ _⟩ nextState
  exact ⟨⟨fun j => (u j).val, fun j => corr j (u j), fun j => size j (u j),
    rfl, fun j => (hs j (u j)).1, fun j => (u j).property, fun j => (hs j (u j)).2⟩⟩

end Strauss.High.Grid
end
