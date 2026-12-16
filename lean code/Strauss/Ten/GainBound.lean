module

public import Strauss.Ten.Duhamel
public import Strauss.Ten.TimeLift

/-! Low and high frequencies for the gain of one Sobolev derivative in 5.A11. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open TauCeti

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {σ t T τ : ℝ}

theorem weight_one_sqrt (η : Space n) : weight 1 η = Real.sqrt (1 + ‖xi η‖ ^ 2) := by
  rw [weight_space,Real.sqrt_eq_rpow]

theorem weight_one_low {η : Space n} (h : ‖xi η‖ ≤ 1) :
    weight 1 η ≤ Real.sqrt 2 := by
  rw [weight_one_sqrt]
  exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (xi η)])

theorem weight_one_high {η : Space n} (h : 1 < ‖xi η‖) :
    weight 1 η ≤ Real.sqrt 2 * ‖xi η‖ := by
  rw [weight_one_sqrt]
  calc
    _ ≤ Real.sqrt (2 * ‖xi η‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = _ := by rw [Real.sqrt_mul zero_le_two,Real.sqrt_sq (norm_nonneg _)]

theorem freq_sine_le_one (t : ℝ) (η : Space n) :
    ‖xi η‖ * ‖waveSinSymbol t η‖ ≤ 1 := by
  have he := congrArg norm (sqrtNegLaplacianSymbol_mul_waveSinSymbol t η)
  rw [sqrtNegLaplacianSymbol_apply,← norm_xi,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),Complex.norm_real,Real.norm_eq_abs] at he
  exact he.trans_le (Real.abs_sin_le_one _)

theorem high_sine_norm (t : ℝ) {η : Space n} (h : 1 < ‖xi η‖) :
    ‖waveSinSymbol t η‖ ≤ ‖xi η‖⁻¹ := by
  rw [← one_div,le_div_iff₀ (zero_lt_one.trans h),mul_comm]
  exact freq_sine_le_one _ _

def gainSymbol (t : ℝ) (η : Space n) : ℂ := (weight 1 η : ℂ) * waveSinSymbol t η

def gainBound (T : ℝ) := Real.sqrt 2 * (1+T)

theorem gainBound_nonneg (hT : 0 ≤ T) : 0 ≤ gainBound T :=
  mul_nonneg (Real.sqrt_nonneg _) (add_nonneg zero_le_one hT)

theorem gainSymbol_bound (ht : |t| ≤ T) (η : Space n) : ‖gainSymbol t η‖ ≤ gainBound T := by
  have hT := (abs_nonneg _).trans ht
  rw [gainSymbol,norm_mul,Complex.norm_real,Real.norm_of_nonneg (weight_pos _ _).le,gainBound]
  rcases le_or_gt ‖xi η‖ 1 with h|h
  · exact mul_le_mul (weight_one_low h)
      ((norm_waveSinSymbol_le _ _).trans (ht.trans (le_add_of_nonneg_left zero_le_one)))
      (norm_nonneg _) (Real.sqrt_nonneg _)
  · calc
      _ ≤ Real.sqrt 2 * ‖xi η‖ * ‖xi η‖⁻¹ :=
        mul_le_mul (weight_one_high h) (high_sine_norm t h) (norm_nonneg _) (by positivity)
      _ = Real.sqrt 2 := mul_inv_cancel_right₀ (zero_lt_one.trans h).ne' _
      _ ≤ _ := le_mul_of_one_le_right (Real.sqrt_nonneg _) (le_add_of_nonneg_right hT)

end Strauss.Ten
