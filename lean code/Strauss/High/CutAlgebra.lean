module

public import Strauss.High.Reuse.ThetaDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The two spatial derivatives of the cutoff contribute the same power of R. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {C D H R : ℝ}

theorem abs_dot_le (u v : Fin n → ℝ) (hu : ∀ j, |u j| ≤ C) (hv : ∀ j, |v j| ≤ D)
    (hC : 0 ≤ C) : |∑ i, u i * v i| ≤ n * (C * D) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, C * D := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (hu i) (hv i) (abs_nonneg _) hC
    _ = _ := by simp

theorem abs_cutError_le (hC : 0 < C) (hR : 0 < R) (θ g : Space n → ℝ) (x : Space n)
    (hθ : (∀ i : Fin n, |PDE.partialDeriv i θ x| ≤ C/R) ∧
      |PDE.laplacian θ x| ≤ C/R^2)
    (hg : |g x| ≤ H ∧ ∀ i : Fin n, |PDE.partialDeriv i g x| ≤ D) :
    |cutError θ g x| ≤ 2 * (n * (C/R * D)) + C/R^2 * H := by
  unfold cutError
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left
      (abs_dot_le _ _ hθ.1 hg.2 (by positivity)) (by norm_num)
  rw [abs_mul]
  exact mul_le_mul hθ.2 hg.1 (abs_nonneg _) (by positivity)

def cutCoeff (n : ℕ) (b κ C : ℝ) :=
  2 * n * C * (3*n*b*κ^(1-(n : ℝ))) + C * (2*b*κ^(2-(n : ℝ)))

theorem cut_scaling (n : ℕ) (hR : 0 < R) (b κ C z : ℝ) :
    2 * (n * (C/R * (3*n*b*κ^(1-(n : ℝ)) * z * R^(1-(n : ℝ))))) +
      C/R^2 * (2*b*κ^(2-(n : ℝ)) * z * R^(2-(n : ℝ))) =
      cutCoeff n b κ C * z / R^n := by
  rw [Real.rpow_sub hR, Real.rpow_sub hR, Real.rpow_one, Real.rpow_two, Real.rpow_natCast]
  unfold cutCoeff
  field_simp

end Strauss.High.Grid
end
