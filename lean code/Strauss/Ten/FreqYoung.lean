module

public import Strauss.Ten.Besov
public import Strauss.Ten.Vendor.FunctionSpaces.Analysis.PowerWeights
public import Strauss.Ten.Vendor.TauCeti.Analysis.Normed.Lp.DiscreteConvolution

/-! Two geometric tails and discrete Young for the slice and fourth difference bounds. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal
open DiscreteConvolution

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

variable {σ : ℝ}

/-- The unweighted low and high frequency factors in the slice bound. -/
def sliceFactor (j ℓ : ℕ) : ℝ :=
  if j ≤ ℓ then 1 else dyadic (-4) j * dyadic 4 ℓ

theorem sliceFactor_pos (j ℓ : ℕ) : 0 < sliceFactor j ℓ := by
  unfold sliceFactor
  split
  · exact one_pos
  · exact mul_pos (dyadic_pos _ _) (dyadic_pos _ _)

/-- The two-sided kernel, with value one at the joining point. -/
def freqKernel (σ : ℝ) (i : ℤ) : ℝ :=
  if i ≤ 0 then 2 ^ ((i : ℝ) * σ) else 2 ^ (-(i : ℝ) * (4 - σ))

theorem freqKernel_pos (σ : ℝ) (i : ℤ) : 0 < freqKernel σ i := by
  unfold freqKernel
  split <;> positivity

theorem dyadic_mul_sliceFactor (σ : ℝ) (j ℓ : ℕ) :
    dyadic σ j * sliceFactor j ℓ = freqKernel σ (j - (ℓ : ℤ)) * dyadic σ ℓ := by
  simp only [dyadic, sliceFactor, freqKernel, Int.cast_sub, Int.cast_natCast]
  by_cases h : j ≤ ℓ
  · rw [ite_eq_left h, ite_eq_left (by omega : (j : ℤ) - ℓ ≤ 0), mul_one, ← Real.rpow_add zero_lt_two]
    congr 1
    ring
  · rw [ite_eq_right h, ite_eq_right (by omega : ¬ (j : ℤ) - ℓ ≤ 0)]
    simp only [← Real.rpow_add zero_lt_two]
    congr 1
    ring

theorem summable_freqKernel (hs : 0 < σ) (hs' : σ < 4) : Summable (freqKernel σ) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · apply (Real.summable_two_rpow_neg_mul (sub_pos.mpr hs')).congr
    intro j
    by_cases h : j = 0
    · simp [h, freqKernel]
    · simp [freqKernel, h]
  · apply (Real.summable_two_rpow_neg_mul hs).congr
    intro j
    simp [freqKernel]

def freqConst (σ : ℝ) : ℝ := ∑' i, freqKernel σ i

theorem freqConst_pos (hs : 0 < σ) (hs' : σ < 4) : 0 < freqConst σ :=
  (freqKernel_pos σ 0).trans_le ((summable_freqKernel hs hs').le_tsum 0
    (fun i _ ↦ (freqKernel_pos σ i).le))

def extendFreq (b : ℕ → ℝ≥0∞) (i : ℤ) := if i < 0 then 0 else b i.toNat

@[simp] theorem extendFreq_nat (b : ℕ → ℝ≥0∞) (j : ℕ) : extendFreq b j = b j := by
  simp [extendFreq]

theorem tsum_extendFreq (b : ℕ → ℝ≥0∞) (f : ℤ → ℝ≥0∞ → ℝ≥0∞) (hf : ∀ i, f i 0 = 0) :
    ∑' i, f i (extendFreq b i) = ∑' j : ℕ, f j (b j) := by
  have hinj : Function.Injective (fun j : ℕ ↦ (j : ℤ)) := Int.ofNat_injective
  rw [← hinj.tsum_eq (f := fun i ↦ f i (extendFreq b i)) ?_]
  · simp only [extendFreq_nat]
  · intro i hi
    by_cases h : i < 0
    · exact (hi (by simp [extendFreq, h, hf])).elim
    · exact ⟨i.toNat, Int.toNat_of_nonneg (le_of_not_gt h)⟩

def freqSum (σ : ℝ) (b : ℕ → ℝ≥0∞) (j : ℕ) : ℝ≥0∞ :=
  ∑' ℓ : ℕ, ENNReal.ofReal (freqKernel σ (j - (ℓ : ℤ))) * b ℓ

theorem freqSum_sq_le (hs : 0 < σ) (hs' : σ < 4) (b : ℕ → ℝ≥0∞) :
    ∑' j, freqSum σ b j ^ 2 ≤ ENNReal.ofReal (freqConst σ) ^ 2 * ∑' ℓ, b ℓ ^ 2 := by
  let K (i : ℤ) := ENNReal.ofReal (freqKernel σ i)
  have hK : ∑' i, K i = ENNReal.ofReal (freqConst σ) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun i ↦ (freqKernel_pos σ i).le)
      (summable_freqKernel hs hs')).symm
  have hb : ∑' i, extendFreq b i ^ 2 = ∑' j, b j ^ 2 :=
    tsum_extendFreq b (fun _ x ↦ x ^ 2) (by simp)
  have he (j : ℕ) : freqSum σ b j = addRingConvolution K (extendFreq b) (j : ℤ) := by
    rw [addRingConvolution_eq_tsum_sub]
    exact (tsum_extendFreq b (fun i x ↦ K (j - i) * x) (by simp)).symm
  simp_rw [he]
  rw [← hK, ← hb]
  exact (tsum_comp_le_tsum_of_injective (f := fun j : ℕ ↦ (j : ℤ)) Int.ofNat_injective
    (fun i ↦ addRingConvolution K (extendFreq b) i ^ 2)).trans
      (tsum_addRingConvolution_sq_le' K (extendFreq b))

end Strauss.Ten
