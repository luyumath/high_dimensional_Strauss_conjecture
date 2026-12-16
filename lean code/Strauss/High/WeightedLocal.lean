module

public import Strauss.High.WeightedMoments
public import Strauss.High.SelectedMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same correction sequence has diverging higher moments on every initial positive ball. -/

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

theorem WeightedCorrectionSequence.power_lower (hW : IsWeight W) (hn : 0 < n) (hc : 0 < c)
    (ht : 0 < t) {y : Space n} {ρ : ℝ}
    (hB : (ball y ρ ∩ {x | 0 < weightedExcess p W w₀ (t,x)}).Nonempty) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ j : ℕ in atTop,
      b * (2 : ℝ)^(-(j : ℝ)) ≤ ∫ x in ball y ρ, s.patch j (t,x) ^ p := by
  have h₀ := s.initial
  have he := weightedExcess_continuous hp hW h₀.regular
  have hi := slice_integrable he (h₀.outside hp) ht.le
  obtain ⟨z,d,_,_,hpos,hj⟩ := select_inner (E := weightedExcess p W w₀) hn ht
    (slice_cont he ht.le) hi (h₀.pos t ht.le) (R := s.radius) (σ := σ)
    (fun j => (s.control j).radius.2) hB
  refine ⟨c/2 * (∫ x in ball z d, weightedExcess p W w₀ (t,x)),mul_pos (half_pos hc) hpos,?_⟩
  filter_upwards [hj] with j hcond
  have hw := (s.valid j).upper
  have hi' := slice_integrable (weightedExcess_continuous hp hW hw.regular) (hw.outside hp) ht.le
  exact integrate_floor (D := ball z d) (half_pos hc).le hi hi' ((s.valid j).floor t ht.le)
    ((s.control j).lower t ht.le (ball z d) (ball y ρ) hcond.1 hcond.2)

theorem WeightedCorrectionSequence.local_moments (hW : IsWeight W) (hn : 0 < n) (hc : 0 < c) (hC : 0 < C)
    (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (hσ : 0 < σ) (hσ' : σ ≤ 1) (ht : 0 < t) {y : Space n} {ρ : ℝ}
    (hB : (ball y ρ ∩ {x | 0 < weightedExcess p W w₀ (t,x)}).Nonempty) :
    ∃ b A : ℝ, 0 < b ∧ 0 < A ∧
      (∀ᶠ j : ℕ in atTop, b * (2 : ℝ)^(-(j : ℝ)) ≤ ∫ x in ball y ρ, s.patch j (t,x) ^ p) ∧
      ∀ᶠ j : ℕ in atTop, (∫ x in ball y ρ, s.patch j (t,x)) ≤ A * (2 : ℝ)^(-2*(j : ℝ)^2) := by
  obtain ⟨b,hb,hb'⟩ := s.power_lower hW hn hc ht hB
  obtain ⟨x,_,hx⟩ := hB
  have hm := s.initial.mass_pos hp hW ht.le (x := x) hx
  exact ⟨b,3^p * C * (Real.exp t * maxMass (total (weightedExcess p W w₀))),hb,by positivity,hb',
    Eventually.of_forall (s.first_moment hW hC hθ hθ' hσ hσ' ht.le (ball y ρ))⟩

theorem WeightedCorrectionSequence.high_local (hW : IsWeight W) (hn : 0 < n) (hc : 0 < c) (hC : 0 < C)
    (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (hσ : 0 < σ) (hσ' : σ ≤ 1) (ht : 0 < t) {y : Space n} {ρ : ℝ}
    (hB : (ball y ρ ∩ {x | 0 < weightedExcess p W w₀ (t,x)}).Nonempty) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun j => ∫ x in ball y ρ, s.patch j (t,x) ^ (p+η)) atTop atTop := by
  obtain ⟨b,A,hb,hA,hmin,hmax⟩ := s.local_moments hW hn hc hC hθ hθ' hσ hσ' ht hB
  exact high_local_of_moments hp hη (fun j x => s.patch j (t,x)) (ball y ρ)
    (fun j => (test_slice (s.patch j) t).1) (fun j => (test_slice (s.patch j) t).2)
    (fun j x => (s.control j).pos (t,x)) hb hA hmin hmax

end Strauss.High.Grid
end
