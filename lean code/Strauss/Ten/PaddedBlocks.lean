module

public import Strauss.Ten.TimeBesov

/-! The first N+1 weighted blocks, padded by zeros, and the quantity D_N in 5.A10. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (σ : ℝ) (hr : r ≠ ⊤)

def paddedBlocks (N : ℕ) : SpatialLp n r →L[ℂ] SquareFamily (SpatialLp n r) :=
  ∑ j ∈ Finset.range (N+1),
    (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ SpatialLp n r) 2 j).comp
      ((dyadic σ j : ℂ) • blockLp hr j)

theorem paddedBlocks_apply (N : ℕ) (f : SpatialLp n r) :
    paddedBlocks σ hr N f = ∑ j ∈ Finset.range (N+1),
      lp.single (E := fun _ : ℕ ↦ SpatialLp n r) 2 j
        (weightedFamily σ (fun k ↦ blockLp hr k f) j) := by
  simp only [paddedBlocks,sum_apply,ContinuousLinearMap.comp_apply,
    smul_apply,lp.singleContinuousLinearMap_apply,weightedFamily]

def finiteBesov (N : ℕ) (f : SpatialLp n r) : ℝ :=
  ‖paddedBlocks σ hr N f‖

theorem finiteBesov_sq (N : ℕ) (f : SpatialLp n r) :
    finiteBesov σ hr N f ^ 2 =
      ∑ j ∈ Finset.range (N+1), dyadic σ j ^ 2 * ‖blockLp hr j f‖ ^ 2 := by
  rw [finiteBesov,paddedBlocks_apply]
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,norm_weightedFamily,mul_pow] using
    lp.norm_sum_single (E := fun _ : ℕ ↦ SpatialLp n r) (p := 2) (by norm_num)
      (weightedFamily σ (fun k ↦ blockLp hr k f)) (Finset.range (N+1))

theorem finiteBesov_formula (N : ℕ) (f : SpatialLp n r) :
    finiteBesov σ hr N f =
      Real.sqrt (∑ j ∈ Finset.range (N+1), (2:ℝ) ^ (2 * σ * j) * ‖blockLp hr j f‖ ^ 2) := by
  simp_rw [← dyadic_sq,← finiteBesov_sq,finiteBesov,Real.sqrt_sq (norm_nonneg _)]

theorem continuous_finiteBesov (N : ℕ) : Continuous (finiteBesov (n := n) σ hr N) :=
  (paddedBlocks σ hr N).continuous.norm

end Strauss.Ten
