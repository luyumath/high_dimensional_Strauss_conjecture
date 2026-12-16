module

public import Strauss.High.WeightedMass
public import Strauss.High.IterationCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The unweighted linear term and the small scale of each patch. -/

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

theorem WeightedCorrectionSequence.fixed_scale (hW : IsWeight W) (hσ : 0 < σ) (ht : 0 ≤ t) (j : ℕ) :
    (∫ x, weightedCost p hp (W (t,x)) σ (s.patch j (t,x)) (field (s.patch j) (t,x))) ≤
      3^p * C * total (weightedExcess p W (s.value j)) t := by
  obtain ⟨ha,hb⟩ := iterationScale_bounds hσ j
  have hi := fun (a : ℝ) => (weightedCost_integrable hp hW ht (σ := a)
    (test_slice (s.patch j) t) (field_slice (s.patch j) t)).2
  refine le_trans (integral_mono (hi σ) (hi (iterationScale σ j)) ?_)
    ((s.control j).increment t ht)
  intro x
  exact add_le_add le_rfl (div_le_div_of_nonneg_left ((s.control j).pos (t,x))
    (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le hb 2))

theorem WeightedCorrectionSequence.first_integral (hW : IsWeight W) (hσ : 0 < σ) (ht : 0 ≤ t) (j : ℕ) :
    (∫ x, s.patch j (t,x)) ≤
      3^p * C * total (weightedExcess p W (s.value j)) t * iterationScale σ j ^ 2 := by
  have hi := (weightedCost_integrable hp hW ht (σ := iterationScale σ j) (test_slice (s.patch j) t)
    (field_slice (s.patch j) t)).2
  apply (div_le_iff₀ (sq_pos_of_pos (iterationScale_bounds hσ j).1)).mp
  rw [← integral_div]
  refine (integral_mono ((test_integrable (s.patch j) t).div_const _) hi ?_).trans
    ((s.control j).increment t ht)
  intro x
  have hw := (hW.2 (t,x) ht).1.le
  exact le_add_of_nonneg_left (add_nonneg
    (mul_nonneg hw (Real.rpow_nonneg ((s.control j).pos (t,x)) p))
    (mul_nonneg (Real.rpow_nonneg hw _) (Real.rpow_nonneg (norm_nonneg _) _)))

theorem WeightedCorrectionSequence.first_moment (hW : IsWeight W) (hC : 0 < C)
    (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (hσ : 0 < σ) (hσ' : σ ≤ 1) (ht : 0 ≤ t) (B : Set (Space n)) (j : ℕ) :
    (∫ x in B, s.patch j (t,x)) ≤
      (3^p * C * (Real.exp t * maxMass (total (weightedExcess p W w₀)))) * (2 : ℝ)^(-2*(j : ℝ)^2) := by
  have ha : 0 ≤ (3 : ℝ)^p * C := by positivity
  have hb := mul_nonneg ha (mul_nonneg (Real.exp_pos t).le (s.initial.mass_nonneg hp hW))
  have hd : iterationScale σ j ^ 2 ≤ (2 : ℝ)^(-2*(j : ℝ)^2) := by
    rw [iterationScale_sq]
    exact mul_le_of_le_one_right (Real.rpow_nonneg zero_le_two _)
      (pow_le_one₀ hσ.le hσ')
  have hs := setIntegral_le_integral (s := B) (test_integrable (s.patch j) t)
    (ae_of_all _ fun x => (s.control j).pos (t,x))
  exact (hs.trans (s.first_integral hW hσ ht j)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (s.bounded hW hθ hθ' ht j) ha) hd (sq_nonneg _) hb)

end Strauss.High.Grid
end
