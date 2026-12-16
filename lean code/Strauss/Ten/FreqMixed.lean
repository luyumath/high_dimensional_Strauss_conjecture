module

public import Strauss.Ten.FreqYoung
public import Strauss.Free.Vendor.FunctionSpaces.Analysis.Lp.MixedNorms

/-! Weighted square sums in the mixed-norm step of the coordinate localization. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

variable {σ : ℝ} {r : ℝ≥0∞}

/-- The Besov square sum on a sequence of block norms, prior to finiteness. -/
def eFreqNorm (σ : ℝ) (a : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.lqNorm 2 (fun j ↦ ENNReal.ofReal (dyadic σ j) * a j)

theorem eFreqNorm_sq (σ : ℝ) (a : ℕ → ℝ≥0∞) :
    eFreqNorm σ a ^ 2 = ∑' j, ENNReal.ofReal (dyadic σ j ^ 2) * a j ^ 2 := by
  rw [eFreqNorm, ENNReal.lqNorm_two_sq]
  exact tsum_congr fun j ↦ by rw [mul_pow, ENNReal.ofReal_pow (dyadic_pos _ _).le]

theorem eFreqNorm_sq_lp [Fact (1 ≤ r)] (σ : ℝ) (g : ℕ → SpatialLp n r) :
    eFreqNorm σ (fun j ↦ ‖g j‖ₑ) ^ 2 = eBlockSum σ g := eFreqNorm_sq _ _

theorem freqSum_lqNorm_le (hs : 0 < σ) (hs' : σ < 4) (b : ℕ → ℝ≥0∞) :
    ENNReal.lqNorm 2 (freqSum σ b) ≤ ENNReal.ofReal (freqConst σ) * ENNReal.lqNorm 2 b := by
  rw [← ENNReal.pow_le_pow_left_iff (n := 2) two_ne_zero, mul_pow,
    ENNReal.lqNorm_two_sq, ENNReal.lqNorm_two_sq]
  exact freqSum_sq_le hs hs' b

theorem freqSum_slice_eq (σ : ℝ) (a : ℕ → ℝ≥0∞) (C : ℝ≥0∞) (j : ℕ) :
    ENNReal.ofReal (dyadic σ j) * (∑' ℓ, C * ENNReal.ofReal (sliceFactor j ℓ) * a ℓ) =
      C * freqSum σ (fun ℓ ↦ ENNReal.ofReal (dyadic σ ℓ) * a ℓ) j := by
  unfold freqSum
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun ℓ ↦ ?_
  have he := congrArg ENNReal.ofReal (dyadic_mul_sliceFactor σ j ℓ)
  rw [ENNReal.ofReal_mul (dyadic_pos _ _).le, ENNReal.ofReal_mul (freqKernel_pos _ _).le] at he
  calc
    _ = C * (ENNReal.ofReal (dyadic σ j) * ENNReal.ofReal (sliceFactor j ℓ)) * a ℓ := by ring
    _ = _ := by rw [he]; ring

theorem eFreqNorm_slice_le (hs : 0 < σ) (hs' : σ < 4) (a b : ℕ → ℝ≥0∞)
    (C : ℝ≥0∞) (h : ∀ j, b j ≤ ∑' ℓ, C * ENNReal.ofReal (sliceFactor j ℓ) * a ℓ) :
    eFreqNorm σ b ≤ C * ENNReal.ofReal (freqConst σ) * eFreqNorm σ a := by
  unfold eFreqNorm
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_right (freqSum_lqNorm_le hs hs'
    (fun ℓ ↦ ENNReal.ofReal (dyadic σ ℓ) * a ℓ)) C)
  rw [← ENNReal.lqNorm_const_mul]
  refine ENNReal.lqNorm_mono fun j ↦ ?_
  rw [← freqSum_slice_eq]
  exact mul_le_mul_right (h j) _

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem measurable_eFreqNorm (σ : ℝ) {b : ℕ → X → ℝ≥0∞} (hb : ∀ j, Measurable (b j)) :
    Measurable (fun x ↦ eFreqNorm σ (fun j ↦ b j x)) :=
  measurable_lqNorm_comp (fun j ↦ measurable_const.mul (hb j)) 2

theorem mixed_eFreqNorm_le (σ : ℝ) (hr : 2 ≤ r) (ht : r ≠ ⊤) (b : ℕ → X → ℝ≥0∞) :
    eLpNorm (fun x ↦ eFreqNorm σ (fun j ↦ b j x)) r μ ≤
      eFreqNorm σ (fun j ↦ eLpNorm (b j) r μ) := by
  have hp : 0 < r := lt_of_lt_of_le (by norm_num) hr
  refine (eLpNorm_lqNorm_le_lqNorm_eLpNorm (g := fun j x ↦ ENNReal.ofReal (dyadic σ j) * b j x)
    two_ne_zero hr ht).trans_eq ?_
  simp only [eLpNorm_const_mul_ennreal_of_pos hp, eFreqNorm]

theorem mixed_tsum_le (hr : 1 ≤ r) (ht : r ≠ ⊤) (b : ℕ → X → ℝ≥0∞) :
    eLpNorm (fun x ↦ ∑' j, b j x) r μ ≤ ∑' j, eLpNorm (b j) r μ := by
  simpa only [ENNReal.lqNorm_one] using
    (eLpNorm_lqNorm_le_lqNorm_eLpNorm (μ := μ) (g := b) one_ne_zero hr ht)

theorem mixed_slice_le (hs : 0 < σ) (hs' : σ < 4) (hr : 2 ≤ r) (ht : r ≠ ⊤)
    (a : ℕ → ℝ≥0∞) (b : ℕ → X → ℝ≥0∞) (C : ℝ≥0∞)
    (h : ∀ j, eLpNorm (b j) r μ ≤ ∑' ℓ, C * ENNReal.ofReal (sliceFactor j ℓ) * a ℓ) :
    eLpNorm (fun x ↦ eFreqNorm σ (fun j ↦ b j x)) r μ ≤
      C * ENNReal.ofReal (freqConst σ) * eFreqNorm σ a :=
  (mixed_eFreqNorm_le σ hr ht b).trans (eFreqNorm_slice_le hs hs' _ _ _ h)

end Strauss.Ten
