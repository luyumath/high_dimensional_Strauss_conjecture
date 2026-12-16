module

public import Strauss.High.IterationCost
public import Strauss.High.LocalFloor
public import Strauss.High.Interpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two moment bounds and local divergence for the selected sequence. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p r t σ θ c C : ℝ} {j : ℕ}
variable {w₀ w E : ℝ × Space n → ℝ}
variable {hp : 1 < p} (s : CorrectionSequence p hp r σ c C w₀)

theorem CorrectionSequence.zero_error (hz : ∀ t ≥ 0, ∀ x, excess p w₀ (t,x) = 0)
    (j : ℕ) : s.value j = w₀ ∧ ∀ y, s.patch j y = 0 := by
  have vanish (i : ℕ) (hi : s.value i = w₀) (y : ℝ × Space n) : s.patch i y = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hy
    have he := (s.control i).supp hy
    rw [hi] at he
    exact (show 0 < excess p w₀ y from he.2).ne' (hz y.1 he.1.le y.2)
  suffices h : s.value j = w₀ from ⟨h,vanish j h⟩
  induction j with
  | zero => exact s.start
  | succ i hi =>
    rw [s.add]
    funext y
    rw [Pi.add_apply, vanish i hi, add_zero, hi]

theorem CorrectionSequence.local_moments (hn : 0 < n) (hc : 0 < c) (hC : 0 < C)
    (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (hσ : 0 < σ) (hσ' : σ ≤ 1) (ht : 0 < t) {y : Space n} {ρ : ℝ}
    (hB : (ball y ρ ∩ {x | 0 < excess p w₀ (t,x)}).Nonempty) :
    ∃ b A : ℝ, 0 < b ∧ 0 < A ∧
      (∀ᶠ j : ℕ in atTop, b * (2 : ℝ)^(-(j : ℝ)) ≤ ∫ x in ball y ρ, s.patch j (t,x) ^ p) ∧
      ∀ᶠ j : ℕ in atTop, (∫ x in ball y ρ, s.patch j (t,x)) ≤ A * (2 : ℝ)^(-2*(j : ℝ)^2) := by
  obtain ⟨b,hb,hb'⟩ := s.power_lower hn hc ht hB
  obtain ⟨x,_,hx⟩ := hB
  have hm := s.initial.mass_pos hp ht.le (x := x) hx
  exact ⟨b,3^p * C * (Real.exp t * maxMass (total (excess p w₀))),hb,by positivity,hb',
    Eventually.of_forall (s.first_moment hC hθ hθ' hσ hσ' ht.le (ball y ρ))⟩

theorem CorrectionSequence.high_local (hn : 0 < n) (hc : 0 < c) (hC : 0 < C)
    (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (hσ : 0 < σ) (hσ' : σ ≤ 1) (ht : 0 < t) {y : Space n} {ρ : ℝ}
    (hB : (ball y ρ ∩ {x | 0 < excess p w₀ (t,x)}).Nonempty) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun j => ∫ x in ball y ρ, s.patch j (t,x) ^ (p+η)) atTop atTop := by
  obtain ⟨b,A,hb,hA,hmin,hmax⟩ := s.local_moments hn hc hC hθ hθ' hσ hσ' ht hB
  exact high_local_of_moments hp hη (fun j x => s.patch j (t,x)) (ball y ρ)
    (fun j => (test_slice (s.patch j) t).1) (fun j => (test_slice (s.patch j) t).2)
    (fun j x => (s.control j).pos (t,x)) hb hA hmin hmax

end Strauss.High.Grid
end
