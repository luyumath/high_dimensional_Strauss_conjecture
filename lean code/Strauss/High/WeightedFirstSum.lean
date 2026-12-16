module

public import Strauss.High.WeightedOrder
public import Strauss.High.FirstSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.GeomSum

/-! Summing the unweighted linear term in the weighted estimate. -/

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

theorem WeightedCorrectionSequence.partial (t : ℝ) (x : Space n) (N : ℕ) :
    s.value N (t,x) - w₀ (t,x) = ∑ j ∈ Finset.range N, s.patch j (t,x) := by
  have he (j : ℕ) : s.value (j+1) (t,x) - s.value j (t,x) = s.patch j (t,x) := by
    rw [s.add,Pi.add_apply,add_sub_cancel_left]
  simpa only [he,s.start] using (Finset.sum_range_sub (fun j => s.value j (t,x)) N).symm

theorem WeightedCorrectionSequence.first_sum (t : ℝ) (N : ℕ) :
    (∫ x, ‖s.value N (t,x) - w₀ (t,x)‖) =
      ∑ j ∈ Finset.range N, ∫ x, s.patch j (t,x) := by
  rw [← integral_finsetSum _ (fun j _ => test_integrable (s.patch j) t)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => (congrArg norm (s.partial t x N)).trans
    (Real.norm_of_nonneg (Finset.sum_nonneg (fun j _ => (s.control j).pos (t,x))))

theorem WeightedCorrectionSequence.first_geometric (hW : IsWeight W) (hσ : 0 < σ) (hC : 0 < C)
    (hθ' : cOne p c / 4 < 1) (ht : t ∈ Icc 0 T) (j : ℕ) :
    (∫ x, s.patch j (t,x)) ≤
      ((3:ℝ)^p * C * Real.exp T * maxMass (total (weightedExcess p W w₀))) * σ^2 * (1-cOne p c / 4)^j := by
  have hm := s.initial.mass_nonneg hp hW
  have hρ : 0 ≤ 1-cOne p c / 4 := sub_nonneg.mpr hθ'.le
  have hr := iterationScale_bounds hσ j
  refine (s.first_integral hW hσ ht.1 j).trans ?_
  calc
    _ ≤ 3^p * C * (Real.exp T * ((1-cOne p c / 4)^j * maxMass (total (weightedExcess p W w₀)))) *
        σ^2 := by
      have he := (s.geometric hW ht.1 j).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr ht.2) (mul_nonneg (pow_nonneg hρ _) hm))
      exact mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity))
        (pow_le_pow_left₀ hr.1.le hr.2 2) (sq_nonneg _) (by positivity)
    _ = _ := by ring

theorem WeightedCorrectionSequence.first_partial
    (hW : IsWeight W) (hσ : 0 < σ) (hC : 0 < C) (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (ht : t ∈ Icc 0 T) (N : ℕ) :
    (∫ x, ‖s.value N (t,x) - w₀ (t,x)‖) ≤
      ((3:ℝ)^p * C * Real.exp T * maxMass (total (weightedExcess p W w₀))) / (cOne p c / 4) * σ^2 := by
  have hm := s.initial.mass_nonneg hp hW
  have hg : (∑ j ∈ Finset.range N, (1-cOne p c / 4)^j) ≤ 1 / (cOne p c / 4) := by
    simpa only [Finset.range_eq_Ico,pow_zero,sub_sub_cancel] using
      (geom_sum_Ico_le_of_lt_one (m := 0) (n := N) (sub_nonneg.mpr hθ'.le)
        (sub_lt_self 1 hθ))
  rw [s.first_sum]
  refine (Finset.sum_le_sum (fun j _ => s.first_geometric hW hσ hC hθ' ht j)).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq (by ring)

end Strauss.High.Grid
end
