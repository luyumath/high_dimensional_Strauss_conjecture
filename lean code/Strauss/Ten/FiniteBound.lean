module

public import Strauss.Ten.PaddedBlocks

/-! The pointwise reverse triangle inequality and the Bernstein bound for D_N. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (σ : ℝ) (hr : r ≠ ⊤)

def finiteCost (n : ℕ) (σ : ℝ) (N : ℕ) : ℝ :=
  kernelBound n * Real.sqrt (∑ j ∈ Finset.range (N+1), dyadic σ j ^ 2)

theorem finiteCost_nonneg (n : ℕ) (σ : ℝ) (N : ℕ) : 0 ≤ finiteCost n σ N :=
  mul_nonneg (kernelBound_nonneg n) (Real.sqrt_nonneg _)

theorem finiteBesov_nonneg (N : ℕ) (f : SpatialLp n r) : 0 ≤ finiteBesov σ hr N f :=
  norm_nonneg _

theorem finiteBesov_sub (N : ℕ) (f g : SpatialLp n r) :
    |finiteBesov σ hr N f - finiteBesov σ hr N g| ≤ finiteBesov σ hr N (f-g) := by
  unfold finiteBesov
  rw [map_sub]
  exact abs_norm_sub_norm_le _ _

theorem finiteBesov_le (N : ℕ) (f : SpatialLp n r) :
    finiteBesov σ hr N f ≤ finiteCost n σ N * ‖f‖ := by
  refine (sq_le_sq₀ (finiteBesov_nonneg _ _ _ _)
    (mul_nonneg (finiteCost_nonneg _ _ _) (norm_nonneg _))).mp ?_
  rw [finiteBesov_sq,finiteCost,mul_comm (kernelBound n),mul_assoc,mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (kernelBound_nonneg n) (norm_nonneg _))).mpr
    (norm_blockLp_le hr j f)

end Strauss.Ten
