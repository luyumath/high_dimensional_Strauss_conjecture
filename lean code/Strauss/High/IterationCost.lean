module

public import Strauss.High.IteratedMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The fixed mesh bound for summation and the smaller mesh bound for local interpolation. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p r t σ θ c C : ℝ} {j : ℕ}
variable {w₀ w E : ℝ × Space n → ℝ}
variable {hp : 1 < p} (s : CorrectionSequence p hp r σ c C w₀)

theorem CorrectionSequence.fixed_scale (hσ : 0 < σ) (ht : 0 ≤ t) (j : ℕ) :
    (∫ x, cost p hp σ (s.patch j (t,x)) (field (s.patch j) (t,x))) ≤
      3^p * C * total (excess p (s.value j)) t := by
  obtain ⟨ha,hb⟩ := iterationScale_bounds hσ j
  have hi := fun (a : ℝ) => (cost_integrable hp (R := a)
    (test_slice (s.patch j) t) (field_slice (s.patch j) t)).2
  refine le_trans (integral_mono (hi σ) (hi (iterationScale σ j)) ?_)
    ((s.control j).increment t ht)
  intro x
  exact add_le_add le_rfl (div_le_div_of_nonneg_left ((s.control j).pos (t,x))
    (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le hb 2))

theorem CorrectionSequence.first_integral (hσ : 0 < σ) (ht : 0 ≤ t) (j : ℕ) :
    (∫ x, s.patch j (t,x)) ≤
      3^p * C * total (excess p (s.value j)) t * iterationScale σ j ^ 2 := by
  have hi := (cost_integrable hp (R := iterationScale σ j) (test_slice (s.patch j) t)
    (field_slice (s.patch j) t)).2
  apply (div_le_iff₀ (sq_pos_of_pos (iterationScale_bounds hσ j).1)).mp
  rw [← integral_div]
  refine (integral_mono ((test_integrable (s.patch j) t).div_const _) hi ?_).trans
    ((s.control j).increment t ht)
  intro x
  exact le_add_of_nonneg_left (add_nonneg (Real.rpow_nonneg ((s.control j).pos (t,x)) p)
    (Real.rpow_nonneg (norm_nonneg _) _))

theorem CorrectionSequence.first_moment (hC : 0 < C)
    (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (hσ : 0 < σ) (hσ' : σ ≤ 1) (ht : 0 ≤ t) (B : Set (Space n)) (j : ℕ) :
    (∫ x in B, s.patch j (t,x)) ≤
      (3^p * C * (Real.exp t * maxMass (total (excess p w₀)))) * (2 : ℝ)^(-2*(j : ℝ)^2) := by
  have ha : 0 ≤ (3 : ℝ)^p * C := by positivity
  have hb := mul_nonneg ha (mul_nonneg (Real.exp_pos t).le (s.initial.mass_nonneg hp))
  have hd : iterationScale σ j ^ 2 ≤ (2 : ℝ)^(-2*(j : ℝ)^2) := by
    rw [iterationScale_sq]
    exact mul_le_of_le_one_right (Real.rpow_nonneg zero_le_two _)
      (pow_le_one₀ hσ.le hσ')
  have hs := setIntegral_le_integral (s := B) (test_integrable (s.patch j) t)
    (ae_of_all _ fun x => (s.control j).pos (t,x))
  exact (hs.trans (s.first_integral hσ ht j)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (s.bounded hθ hθ' ht j) ha) hd (sq_nonneg _) hb)

end Strauss.High.Grid
end
