module

public import Strauss.High.WeightedBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Time-zero estimate for the perturbation of the free wave. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {a b p r R t s ε α : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}

theorem weighted_small_adjustment (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 < p) (f : SpatialTest n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ∀ x,
      |ε^(p-1) * jetAdjust (weightedDatum a b p f) (t,x)| ≤ C*t^2 := by
  obtain ⟨M,hM⟩ := f.hasCompactSupport.exists_bound_of_continuous f.contDiff.continuous
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hG : ∀ y, |weightedDatum a b p f y| ≤ M^p := by
    intro y
    rw [abs_of_nonneg (weightedDatum_nonneg ha hb p f y), weightedDatum]
    refine (mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _)
      ((isWeight_weight n ha hb).2 (0,y) le_rfl).2).trans ?_
    exact Real.rpow_le_rpow (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using hM y)
      (by linarith)
  refine ⟨M^p/2, by positivity, ?_⟩
  intro ε hε t ht x
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hε.1.le _)]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (Real.rpow_le_one hε.1.le hε.2 (by linarith : 0 ≤ p-1))).trans
    ((jetAdjust_small hG ht.2 x).trans_eq (by ring))

theorem weighted_initial_error (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 < p) (hV : ContDiffOn ℝ 1 V (forwardDomain n))
    (hs : ∀ t ≥ 0, ∀ x, t+r < ‖x‖ → V (t,x) = 0) (hf : ∀ x, V (0,x) = f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ∀ x,
      |weightedBase a b V f p ε (t,x) - f x| ≤ C*t := by
  obtain ⟨A,hA,h₁⟩ := free_initial_error hV hs hf
  obtain ⟨B,hB,h₂⟩ := weighted_small_adjustment ha hb hp f
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro ε hε t ht x
  rw [weightedBase,add_sub_right_comm, add_mul]
  refine (abs_add_le _ _).trans (add_le_add (h₁ t ht x) ((h₂ ε hε t ht x).trans ?_))
  exact mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_right ht.1 ht.2) hB

end Strauss.High.Grid
end
