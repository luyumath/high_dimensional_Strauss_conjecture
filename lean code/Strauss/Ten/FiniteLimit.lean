module

public import Strauss.Ten.FiniteBound

/-! Increasing the cutoff recovers the full Besov norm, even before finiteness is known. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (σ : ℝ) (hr : r ≠ ⊤)

theorem finiteBesov_enorm_sq (N : ℕ) (f : SpatialLp n r) :
    ‖finiteBesov σ hr N f‖ₑ ^ 2 = ∑ j ∈ Finset.range (N+1),
      ENNReal.ofReal (dyadic σ j ^ 2) * ‖blockLp hr j f‖ₑ ^ 2 := by
  rw [← ofReal_norm,Real.norm_of_nonneg (finiteBesov_nonneg _ _ _ _),
    ← ENNReal.ofReal_pow (finiteBesov_nonneg _ _ _ _),finiteBesov_sq,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]

theorem finiteBesov_mono (f : SpatialLp n r) :
    Monotone (fun N ↦ ‖finiteBesov σ hr N f‖ₑ) := by
  intro M N h
  apply (ENNReal.pow_le_pow_left_iff two_ne_zero).mp
  rw [finiteBesov_enorm_sq,finiteBesov_enorm_sq]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right h 1))

theorem lpBesov_iSup (f : SpatialLp n r) :
    lpBesov σ hr f = ⨆ N, ‖finiteBesov σ hr N f‖ₑ := by
  apply ENNReal.rpow_left_injective (two_ne_zero : (2:ℝ) ≠ 0)
  simp only [ENNReal.rpow_two,lpBesov_sq,eBlockSum,ENNReal.tsum_eq_iSup_nat,
    ENNReal.iSup_pow,finiteBesov_enorm_sq]
  symm
  apply Monotone.iSup_nat_add (k := 1) (f := fun M ↦ ∑ j ∈ Finset.range M,
    ENNReal.ofReal (dyadic σ j ^ 2) * ‖blockLp hr j f‖ₑ ^ 2)
  exact fun _ _ h ↦ Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem finiteBesov_ite (N : ℕ) (f : SpatialLp n r) :
    ‖finiteBesov σ hr N f‖ₑ = ENNReal.lqNorm 2 (fun j ↦
      if j ∈ Finset.range (N+1) then ENNReal.ofReal (dyadic σ j) * ‖blockLp hr j f‖ₑ else 0) := by
  apply ENNReal.rpow_left_injective (two_ne_zero : (2:ℝ) ≠ 0)
  simp only [ENNReal.rpow_two,finiteBesov_enorm_sq,ENNReal.lqNorm_two_sq]
  rw [tsum_eq_sum (s := Finset.range (N+1)) fun j hj ↦ by simp [hj]]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [ite_eq_left hj,mul_pow,ENNReal.ofReal_pow (dyadic_pos _ _).le]

end Strauss.Ten
