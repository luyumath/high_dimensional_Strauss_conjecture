module

public import Strauss.High.AdmissibleStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Selection of the full sequence before any terminal time, test ball or higher exponent. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p r t σ θ c C : ℝ} {j : ℕ}
variable {w₀ w E : ℝ × Space n → ℝ}

structure CorrectionSequence (p : ℝ) (hp : 1 < p) (r σ c C : ℝ)
    (w₀ : ℝ × Space n → ℝ) where
  value : ℕ → ℝ × Space n → ℝ
  patch : ℕ → SpacetimeTest n
  radius : ℕ → ℝ
  start : value 0 = w₀
  add : ∀ j, value (j+1) = value j + ⇑(patch j)
  valid : ∀ j, AdmissibleStep p r (cOne p c / 4) w₀ j (value j)
  control : ∀ j, Reduction p hp (iterationScale σ j) c C (excess p (value j)) (value j)
    (levelRegion (excess p w₀) j) (radius j) (patch j)

set_option maxHeartbeats 700000 in
theorem correction_sequence (hn : 11 ≤ n) (hp : pConf n (by omega) < p) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ 0 < cOne p c / 4 ∧ cOne p c / 4 < 1 ∧
    ∀ (r : ℝ) (w₀ : ℝ × Space n → ℝ), IsSupersolution p r w₀ →
    ∀ σ : ℝ, 0 < σ → Nonempty (CorrectionSequence p (one_lt_of_pConf_lt hp) r σ c C w₀) := by
  obtain ⟨c,C,hc,hC,hθ,hθ',hstep⟩ := classical_correction hn hp
  refine ⟨c,C,hc,hC,hθ,hθ',?_⟩
  intro r w₀ hw₀ σ hσ
  have hp₁ := one_lt_of_pConf_lt hp
  let A := fun j : ℕ => {w // AdmissibleStep p r (cOne p c / 4) w₀ j w}
  have hK := levelRegion_compact (excess_continuous hp₁ hw₀.regular) (hw₀.outside hp₁)
  have step (j : ℕ) (v : A j) : ∃ (R : ℝ) (h : SpacetimeTest n) (z : A (j+1)),
      z.val = v.val + ⇑h ∧ Reduction p hp₁ (iterationScale σ j) c C (excess p v.val)
        v.val (levelRegion (excess p w₀) j) R h := by
    obtain ⟨R,h,hs,hu,ht,hf,hd⟩ := hstep r v.val v.property.upper (iterationScale σ j) _
      (iterationScale_bounds hσ j).1 (hK j) (levelRegion_positive v.property.floor)
    exact ⟨R,h,⟨v.val + ⇑h,v.property.advance hθ' hu ht hf hd⟩,rfl,hs⟩
  choose size corr nextState hs using step
  let u : ∀ j, A j := Nat.rec (motive := A) ⟨w₀,AdmissibleStep.start hw₀ _⟩ nextState
  exact ⟨⟨fun j => (u j).val, fun j => corr j (u j), fun j => size j (u j),
    rfl, fun j => (hs j (u j)).1, fun j => (u j).property, fun j => (hs j (u j)).2⟩⟩

end Strauss.High.Grid
end
