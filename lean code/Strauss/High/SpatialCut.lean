module

public import Strauss.Space
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A smooth spatial cutoff supported strictly inside the ball of radius 2κ, and its dilation. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {κ R : ℝ} {x : Space n}

def theta (hκ : 0 < κ) : ContDiffBump (0 : Space n) :=
  ⟨κ, 3*κ/2, hκ, by linarith⟩

def spaceCut (hκ : 0 < κ) (R : ℝ) (x : Space n) : ℝ :=
  theta hκ (R⁻¹ • x)

theorem spaceCut_smooth (hκ : 0 < κ) (R : ℝ) :
    ContDiff ℝ ∞ (spaceCut (n := n) hκ R) :=
  (theta (n := n) hκ).contDiff.comp (contDiff_id.const_smul R⁻¹)

theorem spaceCut_bounds (hκ : 0 < κ) (R : ℝ) (x : Space n) :
    0 ≤ spaceCut hκ R x ∧ spaceCut hκ R x ≤ 1 :=
  ⟨(theta hκ).nonneg, (theta hκ).le_one⟩

theorem norm_inv_smul (hR : 0 < R) (x : Space n) : ‖R⁻¹ • x‖ = ‖x‖/R := by
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le, div_eq_inv_mul]

theorem spaceCut_one (hκ : 0 < κ) (hR : 0 < R) (hx : ‖x‖ ≤ κ*R) :
    spaceCut hκ R x = 1 := by
  apply (theta hκ).one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_inv_smul hR]
  exact (div_le_iff₀ hR).mpr hx

theorem spaceCut_tsupport (hκ : 0 < κ) (hR : 0 < R) :
    tsupport (spaceCut (n := n) hκ R) ⊆ Metric.ball (0 : Space n) (2*κ*R) := by
  have h : tsupport (spaceCut (n := n) hκ R) ⊆ Metric.closedBall 0 (3*κ/2*R) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! he
    apply hx
    apply (theta hκ).zero_of_le_dist
    rw [dist_zero_right, norm_inv_smul hR]
    exact (le_div_iff₀ hR).mpr he.le
  exact h.trans (Metric.closedBall_subset_ball (mul_lt_mul_of_pos_right (by linarith) hR))

end Strauss.High.Grid
end
