module

public import Strauss.High.ClassicalCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Mesh sizes for all time slices and all higher exponents. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {σ : ℝ}

def iterationScale (σ : ℝ) (j : ℕ) : ℝ := (2 : ℝ)^(-((j : ℝ)^2)) * σ

theorem iterationScale_bounds (hσ : 0 < σ) (j : ℕ) :
    0 < iterationScale σ j ∧ iterationScale σ j ≤ σ :=
  ⟨mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hσ,
    mul_le_of_le_one_left hσ.le
      (Real.rpow_le_one_of_one_le_of_nonpos one_lt_two.le (neg_nonpos.mpr (sq_nonneg _)))⟩

theorem iterationScale_sq (σ : ℝ) (j : ℕ) :
    iterationScale σ j ^ 2 = (2 : ℝ)^(-2*(j : ℝ)^2) * σ^2 := by
  rw [iterationScale, mul_pow, pow_two, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  congr 2
  ring

theorem iterationScale_tendsto (σ : ℝ) :
    Tendsto (iterationScale σ) atTop (𝓝 0) := by
  have hj : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := (tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two).comp (hj.atTop_mul_atTop₀ hj)
  change Tendsto (fun j : ℕ => (2 : ℝ)^(-((j : ℝ)^2)) * σ) atTop (𝓝 0)
  simpa only [Real.rpow_neg zero_le_two, pow_two, Pi.inv_apply,
    Function.comp_apply, zero_mul] using h.inv_tendsto_atTop.mul_const σ

end Strauss.High.Grid
end
