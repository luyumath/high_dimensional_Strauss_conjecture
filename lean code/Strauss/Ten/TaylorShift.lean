module

public import Strauss.Ten.RealInterpolation
public import Strauss.Ten.TaylorPhase
public import Strauss.Ten.Vendor.TauCompat.Analysis.Distribution.SchwartzSpace.Fourier

/-! Lemma 5.A4. At fixed displacement, Plancherel for the actual Taylor remainder. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal LineDeriv

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


def lineFreq (η : ℝ) : ℝ := 2 * Real.pi * η

def taylorAt (m : ℕ) (w : ℝ → ℝ) (x z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), iteratedDeriv j w x * z ^ j / (j.factorial : ℝ)

def taylorError (m : ℕ) (w : ℝ → ℝ) (x z : ℝ) : ℝ := w (x + z) - taylorAt m w x z

theorem taylorAt_zero (m : ℕ) (w : ℝ → ℝ) (x : ℝ) : taylorAt m w x 0 = w x := by
  simp [taylorAt, Finset.sum_range_succ', iteratedDeriv_zero]

theorem taylorError_zero (m : ℕ) (w : ℝ → ℝ) (x : ℝ) : taylorError m w x 0 = 0 := by
  rw [taylorError, taylorAt_zero, add_zero, sub_self]

def schwartzTaylor (m : ℕ) (f : 𝓢(ℝ, ℂ)) (z : ℝ) : 𝓢(ℝ, ℂ) :=
  f.compSubConstCLM ℂ (-z) - ∑ j ∈ Finset.range (m + 1),
    ((z : ℂ)^j / (j.factorial : ℂ)) • (∂^{fun _ : Fin j ↦ (1 : ℝ)} f)

theorem schwartzTaylor_apply (m : ℕ) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) (x z : ℝ) :
    schwartzTaylor m (lineData hw hc) z x = (taylorError m w x z : ℂ) := by
  rw [schwartzTaylor, sub_apply, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add,
    sum_apply, lineData_apply, taylorError, taylorAt, Complex.ofReal_sub, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_apply, smul_eq_mul, iterated_line_apply, lineData_iteratedDeriv, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
  ring

theorem fourier_forward_shift (f : 𝓢(ℝ, ℂ)) (z η : ℝ) :
    𝓕 (f.compSubConstCLM ℂ (-z)) η =
      Complex.exp (((z * lineFreq η : ℝ) : ℂ) * Complex.I) * 𝓕 f η := by
  rw [SchwartzMap.fourier_compSubConstCLM_apply, Real.inner_apply, neg_mul, neg_neg,
    Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, lineFreq,
    show 2 * Real.pi * (z * η) = z * (2 * Real.pi * η) by ring]

theorem fourier_real_deriv (f : 𝓢(ℝ, ℂ)) (j : ℕ) (η : ℝ) :
    𝓕 (∂^{fun _ : Fin j ↦ (1 : ℝ)} f) η =
      ((lineFreq η : ℂ) * Complex.I) ^ j * 𝓕 f η := by
  rw [SchwartzMap.fourier_iteratedLineDerivOp_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Real.inner_apply, mul_one, smul_eq_mul, lineFreq]
  push_cast
  ring

theorem fourier_schwartzTaylor (m : ℕ) (f : 𝓢(ℝ, ℂ)) (z η : ℝ) :
    𝓕 (schwartzTaylor m f z) η = taylorPhase m (z * lineFreq η) * 𝓕 f η := by
  rw [schwartzTaylor, fourier_sub, fourier_sum, sub_apply, sum_apply,
    fourier_forward_shift, taylorPhase, sub_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fourier_smul, smul_apply, smul_eq_mul, fourier_real_deriv, Complex.ofReal_mul,
    mul_assoc (z : ℂ), mul_pow]
  ring

theorem taylor_plancherel (m : ℕ) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) (z : ℝ) :
    (∫⁻ x, ENNReal.ofReal (|taylorError m w x z| ^ 2)) = ∫⁻ η : ℝ,
      ENNReal.ofReal (‖taylorPhase m (z * lineFreq η)‖ ^ 2) * ‖𝓕 (lineData hw hc) η‖ₑ ^ 2 := by
  have h := schwartz_plancherel (schwartzTaylor m (lineData hw hc) z)
  simp only [schwartzTaylor_apply, Complex.norm_real, Real.norm_eq_abs,
    fourier_schwartzTaylor, norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at h
  simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using h

end Strauss.Ten
