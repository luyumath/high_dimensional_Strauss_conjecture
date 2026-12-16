module

public import Strauss.High.DataRadius
public import Strauss.High.Indices
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Consequences of the free-wave estimate in Section 2.2. Its proof is a separate step. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {a b p r R t T ε m₀ : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}

theorem free_global_decay (hn : 11 ≤ n)
    (hdec : ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ < m n → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ∀ x : Space n,
      |V (t,x)| ≤ C*(1+t+‖x‖)^(-m n)*(1+|t-‖x‖|)^(-ℓ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ∀ x, |V (t,x)| ≤ C * (1+t)^(-m n) := by
  have hm : 0 < m n := by linarith [five_le_m hn]
  obtain ⟨C,hC,h⟩ := hdec 0 le_rfl hm
  refine ⟨C,hC,?_⟩
  intro t ht x
  have he := h t ht x
  rw [neg_zero, Real.rpow_zero, mul_one] at he
  exact he.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (by positivity) (le_add_of_nonneg_right (norm_nonneg x)) (neg_nonpos.mpr hm.le)) hC)

theorem free_interior_decay (hn : 11 ≤ n)
    (hdec : ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ < m n → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ∀ x : Space n,
      |V (t,x)| ≤ C*(1+t+‖x‖)^(-m n)*(1+|t-‖x‖|)^(-ℓ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 1, ∀ x, ‖x‖ ≤ t/2 →
      |V (t,x)| ≤ C*(1+t)^(-m n - 1) := by
  have hm : 1 < m n := by linarith [five_le_m hn]
  obtain ⟨C,hC,h⟩ := hdec 1 zero_le_one hm
  refine ⟨2*C,by positivity,?_⟩
  intro t ht x hx
  have ht₀ : 0 ≤ t := by linarith
  have ht₁ : 0 < 1+t := by positivity
  have hrad := Real.rpow_le_rpow_of_nonpos ht₁ (le_add_of_nonneg_right (norm_nonneg x))
    (show -m n ≤ 0 by linarith)
  have hlo : (1+t)/2 ≤ 1+|t-‖x‖| := by linarith [le_abs_self (t-‖x‖)]
  have hi := Real.rpow_le_rpow_of_nonpos (by positivity) hlo
    (show (-1 : ℝ) ≤ 0 by norm_num)
  refine (h t ht₀ x).trans ((mul_le_mul (mul_le_mul_of_nonneg_left hrad hC)
    hi (by positivity) (by positivity)).trans_eq ?_)
  rw [sub_eq_add_neg, Real.rpow_add ht₁, Real.rpow_neg_one, Real.rpow_neg_one, inv_div]
  ring

theorem free_decay_alpha (hn : 11 ≤ n) (ha : a < m n)
    (hdec : ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ < m n → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ∀ x : Space n,
      |V (t,x)| ≤ C*(1+t+‖x‖)^(-m n)*(1+|t-‖x‖|)^(-ℓ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ∀ x, |V (t,x)| ≤ C*(1+t)^(-a) := by
  obtain ⟨C,hC,h⟩ := free_global_decay hn hdec
  refine ⟨C,hC,?_⟩
  intro t ht x
  exact (h t ht x).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right ht)
      (neg_le_neg ha.le)) hC)

end Strauss.High.Grid
end
