module

public import Strauss.High.LocalSelection
public import Strauss.High.IteratedMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The lower bound for the p-th moment on a fixed test ball. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p r t σ θ c C : ℝ} {j : ℕ}
variable {w₀ w E : ℝ × Space n → ℝ}
variable {hp : 1 < p} (s : CorrectionSequence p hp r σ c C w₀)

theorem integrate_floor {f g : Space n → ℝ} {D : Set (Space n)} {κ L : ℝ}
    (hκ : 0 ≤ κ) (hf : Integrable f) (hg : Integrable g)
    (hfg : ∀ x, (2 : ℝ)^(-(j : ℝ)) * f x ≤ g x)
    (hl : κ * (∫ x in D, g x) ≤ L) :
    κ * (∫ x in D, f x) * (2 : ℝ)^(-(j : ℝ)) ≤ L := by
  have hi := integral_mono (μ := volume.restrict D)
    ((hf.const_mul ((2 : ℝ)^(-(j : ℝ)))).integrableOn)
    hg.integrableOn hfg
  rw [integral_const_mul] at hi
  rw [mul_assoc, mul_comm (∫ x in D, f x)]
  exact (mul_le_mul_of_nonneg_left hi hκ).trans hl

theorem CorrectionSequence.power_lower (hn : 0 < n) (hc : 0 < c)
    (ht : 0 < t) {y : Space n} {ρ : ℝ}
    (hB : (ball y ρ ∩ {x | 0 < excess p w₀ (t,x)}).Nonempty) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ j : ℕ in atTop,
      b * (2 : ℝ)^(-(j : ℝ)) ≤ ∫ x in ball y ρ, s.patch j (t,x) ^ p := by
  have h₀ := s.initial
  have he := excess_continuous hp h₀.regular
  have hi := slice_integrable he (h₀.outside hp) ht.le
  obtain ⟨z,d,_,_,hpos,hj⟩ := select_inner (E := excess p w₀) hn ht
    (slice_cont he ht.le) hi (h₀.pos t ht.le) (R := s.radius) (σ := σ)
    (fun j => (s.control j).radius.2) hB
  refine ⟨c/2 * (∫ x in ball z d, excess p w₀ (t,x)),mul_pos (half_pos hc) hpos,?_⟩
  filter_upwards [hj] with j hcond
  have hw := (s.valid j).upper
  have hi' := slice_integrable (excess_continuous hp hw.regular) (hw.outside hp) ht.le
  exact integrate_floor (D := ball z d) (half_pos hc).le hi hi' ((s.valid j).floor t ht.le)
    ((s.control j).lower t ht.le (ball z d) (ball y ρ) hcond.1 hcond.2)

end Strauss.High.Grid
end
