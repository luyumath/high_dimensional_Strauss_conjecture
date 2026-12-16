module

public import Strauss.Ten.Line
public import Strauss.Ten.Vendor.FunctionSpaces.Rd.Sobolev.DerivativeKernels

/-! Plancherel at the integer endpoint of Lemma 5.A3. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal LineDeriv

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem schwartz_sq_eq (f : 𝓢(V, ℂ)) :
    ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) = ‖f.toLp 2‖ₑ ^ 2 := by
  rw [Rd.enorm_sq_eq_lintegral]
  refine lintegral_congr_ae ?_
  filter_upwards [f.coeFn_toLp 2] with x hx
  rw [hx, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem schwartz_plancherel (f : 𝓢(V, ℂ)) :
    ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) =
    ∫⁻ η, ENNReal.ofReal (‖𝓕 f η‖ ^ 2) := by
  rw [schwartz_sq_eq, schwartz_sq_eq, ← SchwartzMap.toLp_fourier_eq, Rd.enorm_fourier_Lp_two]

theorem norm_fourier_iterated_line (j : ℕ) (f : 𝓢(ℝ, ℂ)) (η : ℝ) :
    ‖𝓕 (∂^{fun _ : Fin j ↦ (1 : ℝ)} f) η‖ =
      ‖(2 * Real.pi) • η‖ ^ j * ‖𝓕 f η‖ := by
  rw [SchwartzMap.fourier_iteratedLineDerivOp_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, norm_smul, norm_pow, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.inner_apply, mul_one, norm_smul, norm_mul, Complex.norm_real,
    norm_mul, Complex.norm_ofNat, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- Exact derivative energy before bounding the homogeneous multiplier by the Bessel weight. -/
theorem iteratedDeriv_plancherel (j : ℕ) (f : 𝓢(ℝ, ℂ)) :
    ∫⁻ x, ENNReal.ofReal (‖iteratedDeriv j (⇑f) x‖ ^ 2) =
      ∫⁻ η : ℝ, ENNReal.ofReal ((‖(2 * Real.pi) • η‖ ^ j) ^ 2) * ‖𝓕 f η‖ₑ ^ 2 := by
  simp_rw [← iterated_line_apply]
  rw [schwartz_plancherel]
  refine lintegral_congr fun η ↦ ?_
  rw [norm_fourier_iterated_line, mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem iteratedDeriv_two_le (j : ℕ) (f : 𝓢(ℝ, ℂ)) :
    ∫⁻ x, ENNReal.ofReal (‖iteratedDeriv j (⇑f) x‖ ^ 2) ≤ eHsSq j (f.toLp 2) := by
  rw [iteratedDeriv_plancherel, eHsSq_schwartz]
  refine lintegral_mono fun η ↦ mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [weight_sq_eq, Real.rpow_natCast, ← pow_mul, mul_comm j, pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_left zero_le_one) _

def derivPower (j : ℕ) (q : ℝ) (f : 𝓢(ℝ, ℂ)) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖iteratedDeriv j (⇑f) x‖ ^ q)

theorem derivPower_endpoint {j : ℕ} (hj : 1 ≤ j) (f : 𝓢(ℝ, ℂ)) :
    derivPower j (2 * (j : ℝ) / j) f ≤ eHsSq j (f.toLp 2) := by
  have hj' : (j : ℝ) ≠ 0 := by positivity
  rw [derivPower, mul_div_cancel_right₀ _ hj']
  simpa only [Real.rpow_two] using iteratedDeriv_two_le j f

end Strauss.Ten
