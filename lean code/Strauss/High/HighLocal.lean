module

public import Strauss.High.SelectedMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Section 3.5. One sequence for all admissible balls, exponents and times. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p r t σ θ c C : ℝ} {j : ℕ}
variable {w₀ w E : ℝ × Space n → ℝ}
variable {hp : 1 < p} (s : CorrectionSequence p hp r σ c C w₀)

theorem CorrectionSequence.step_bounds (j : ℕ) :
    (∀ t ≥ 0, ∀ x, excess p (s.value j) (t,x)/2 ≤ excess p (s.value (j+1)) (t,x)) ∧
    maxMass (total (excess p (s.value (j+1)))) ≤
      (1 - cOne p c / 4) * maxMass (total (excess p (s.value j))) := by
  rw [s.add]
  exact ⟨fun _ ht x => (s.control j).excess_half (s.valid j).upper ht x,
    (s.control j).excess_decay (s.valid j).upper⟩

/-- The local high moments of the corrections diverge. The starting function
need only satisfy the hypotheses of the reduction proposition. -/
theorem high_local_sequence (hn : 11 ≤ n) (hp : pConf n (by omega) < p) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ 0 < cOne p c / 4 ∧ cOne p c / 4 < 1 ∧
    ∀ (r : ℝ) (w₀ : ℝ × Space n → ℝ), IsSupersolution p r w₀ →
    ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
    ∃ s : CorrectionSequence p (one_lt_of_pConf_lt hp) r σ c C w₀,
      (∀ j : ℕ, ∀ t ≥ 0, (∫ x, cost p (one_lt_of_pConf_lt hp) σ (s.patch j (t,x))
        (field (s.patch j) (t,x))) ≤ 3^p * C * total (excess p (s.value j)) t) ∧
      ∀ t : ℝ, 0 < t → ∀ (y : Space n) (ρ : ℝ),
        (ball y ρ ∩ {x | 0 < excess p w₀ (t,x)}).Nonempty →
        ∀ η : ℝ, 0 < η →
          Tendsto (fun j => ∫ x in ball y ρ, s.patch j (t,x) ^ (p+η)) atTop atTop := by
  obtain ⟨c,C,hc,hC,hθ,hθ',hseq⟩ := correction_sequence hn hp
  refine ⟨c,C,hc,hC,hθ,hθ',?_⟩
  intro r w₀ hw₀ σ hσ hσ'
  obtain ⟨s⟩ := hseq r w₀ hw₀ σ hσ
  exact ⟨s, fun j _ ht => s.fixed_scale hσ ht j, fun _ ht _ _ hB _ hη =>
    s.high_local (by omega) hc hC hθ hθ' hσ hσ' ht hB hη⟩

end Strauss.High.Grid
end
