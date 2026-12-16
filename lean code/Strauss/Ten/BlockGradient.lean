module

public import Strauss.Ten.TimeFrequency
public import Strauss.Ten.BlockWave
public import Strauss.Ten.HsLiminf
public import Strauss.Ten.DerivSquare

/-! The gradient loss and the exact data square sum in the second step of §5.2. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal


namespace Strauss.Ten
open Strauss.Free



variable {n : ℕ}

theorem gradient_blockTwo (j : ℕ) (f : L2 n) :
    gradientNorm (blockTwo j f) ≤ 2 * ENNReal.ofReal (dyadic 1 j) * ‖blockTwo j f‖ₑ := by
  have he : 2 * ENNReal.ofReal (dyadic 1 j) = ENNReal.ofReal (2 ^ (j+1)) := by
    rw [dyadic_eq, Real.rpow_one, pow_succ', ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [he, ← ENNReal.pow_le_pow_left_iff (n := 2) two_ne_zero, gradientNorm_sq, gradientSq, mul_pow, ← Rd.enorm_fourier_Lp_two,
    Rd.enorm_sq_eq_lintegral, ← ENNReal.ofReal_pow (by positivity),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [fourier_blockTwo j f] with η h
  by_cases hη : 2 ^ (j+1) ≤ ‖xi η‖
  · simp [h,piece_zero_high hη]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge hη) 2)) _

def dataFreqSq (σ : ℝ) (h k : L2 n) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal (dyadic σ j ^ 2) *
    ((ENNReal.ofReal (dyadic 1 j)) ^ 2 * ‖blockTwo j h‖ₑ ^ 2 + ‖blockTwo j k‖ₑ ^ 2)

theorem dataFreqSq_eq (σ : ℝ) (h k : L2 n) :
    dataFreqSq σ h k = eBesovTwoSq (σ + 1) h + eBesovTwoSq σ k := by
  simp only [dataFreqSq, mul_add, tsum_add, eBesovTwoSq, dyadic_add, mul_pow,
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (dyadic_pos _ _).le, mul_assoc]

theorem exists_blockCost (n : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : L2 n,
      eFreqNorm σ (fun j ↦ ‖blockTwo j f‖ₑ) ≤ ENNReal.ofReal C * eHsNorm σ f := by
  obtain ⟨_,C,_,hC,hb⟩ := besovTwo_compare (n := n) σ
  refine ⟨Real.sqrt C,Real.sqrt_pos.mpr hC, fun f ↦ ?_⟩
  rw [← ENNReal.pow_le_pow_left_iff (n := 2) two_ne_zero,eFreqNorm_sq,mul_pow,eHsNorm_sq,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg C),Real.sq_sqrt hC.le]
  exact (hb f).2

theorem dataFreqSq_bound (σ : ℝ) (h k : L2 n) :
    dataFreqSq σ h k ≤ (eFreqNorm (σ+1) (fun j ↦ ‖blockTwo j h‖ₑ) +
      eFreqNorm σ (fun j ↦ ‖blockTwo j k‖ₑ)) ^ 2 := by
  rw [dataFreqSq_eq,add_sq,eFreqNorm_sq,eFreqNorm_sq]
  exact add_le_add_left le_self_add _

end Strauss.Ten
