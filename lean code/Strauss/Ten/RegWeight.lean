module

public import Strauss.Ten.RegSum

/-! Integer Sobolev control of the regularized family, in angular frequency. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {w : ℝ → ℝ} {p δ : ℝ} {k : ℕ}

theorem weight_sq_nat_le (k : ℕ) (η : ℝ) :
    weight k η ^ 2 ≤ (2:ℝ)^(k-1) * (1 + (‖(2 * Real.pi) • η‖ ^ k)^2) := by
  rw [weight_sq_eq, Real.rpow_natCast, ← pow_mul, mul_comm k, pow_mul]
  simpa only [one_pow] using
    add_pow_le (zero_le_one : (0:ℝ) ≤ 1) (sq_nonneg ‖(2 * Real.pi) • η‖) k

theorem eHsSq_nat_schwartz (k : ℕ) (f : 𝓢(ℝ, ℂ)) :
    eHsSq k (f.toLp 2) ≤ ENNReal.ofReal ((2:ℝ)^(k-1)) *
      ((∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2)) +
       ∫⁻ x, ENNReal.ofReal (‖iteratedDeriv k (⇑f) x‖ ^ 2)) := by
  rw [eHsSq_schwartz, schwartz_plancherel, iteratedDeriv_plancherel,
    ← lintegral_add_left (((𝓕 f).continuous.norm.pow 2).measurable.ennreal_ofReal),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun η ↦ (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (weight_sq_nat_le k η)) le_rfl).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^(k-1)),
    ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one, mul_assoc,
    add_mul, one_mul, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem eHsSq_nat_line (k : ℕ) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    eHsSq k ((lineData hw hc).toLp 2) ≤ ENNReal.ofReal ((2:ℝ)^(k-1)) *
      ((∫⁻ x, ENNReal.ofReal (w x ^ 2)) +
       ∫⁻ x, ENNReal.ofReal (iteratedDeriv k w x ^ 2)) := by
  simpa only [lineData_iteratedDeriv, lineData_apply, Complex.norm_real, Real.norm_eq_abs,
    sq_abs] using eHsSq_nat_schwartz k (lineData hw hc)

theorem line_sq_le (k : ℕ) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    ∫⁻ x, ENNReal.ofReal (w x ^ 2) ≤ ENNReal.ofReal (lineNormSq k hw hc) := by
  rw [(lineNormSq_spec (Nat.cast_nonneg k) hw hc).2]
  refine le_trans ?_ (enorm_sq_le_eHsSq (Nat.cast_nonneg _) _)
  rw [← schwartz_sq_eq]
  simp only [lineData_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, le_refl]

theorem regPower_integral (k : ℕ) (hp : 1 < p) (hδ : 0 < δ) (hd : δ < 1)
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (ht : eLpNorm w ⊤ volume ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (regPower p δ (w x) ^ 2) ≤
      ENNReal.ofReal (regBound p ^ 2 * lineNormSq k hw hc) := by
  refine lintegral_scaled_bound (sq_nonneg _) (fun x ↦ ?_) (line_sq_le k hw hc)
  have hh := pow_le_pow_left₀ (abs_nonneg _)
    (regPower_value hδ hd hp (abs_le_of_top_le hw hc ht x)) 2
  rwa [sq_abs, mul_pow, sq_abs] at hh

def regDatum (p : ℝ) (hδ : 0 < δ) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    𝓢(ℝ, ℂ) :=
  lineData ((contDiff_regPower hδ p).comp hw) (hc.comp_left (regPower_zero hδ p))

theorem regDatum_apply (p : ℝ) (hδ : 0 < δ) (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) (x : ℝ) :
    regDatum p hδ hw hc x = (regPower p δ (w x) : ℂ) := rfl

theorem regPower_sobolev (hp : 1 < p) (hk : 2 ≤ k) (hk' : k < 4)
    (hkp : (k:ℝ) < p+1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w),
      eLpNorm w ⊤ volume ≤ 1 → ∀ {δ : ℝ} (hδ : 0 < δ), δ < 1 →
      eHsSq k ((regDatum p hδ hw hc).toLp 2) ≤
        ENNReal.ofReal C * eHsSq k ((lineData hw hc).toLp 2) := by
  obtain ⟨C,hC,h⟩ := regPower_deriv_integral hp hk hk' hkp
  have hr := regBound_pos p
  refine ⟨(2:ℝ)^(k-1) * (regBound p ^ 2 + C), by positivity,
    fun {w} hw hc ht {δ} hδ hd ↦ ?_⟩
  refine (eHsSq_nat_line k ((contDiff_regPower hδ p).comp hw)
    (hc.comp_left (regPower_zero hδ p))).trans ?_
  refine (mul_le_mul' le_rfl (add_le_add (regPower_integral k hp hδ hd hw hc ht)
    (h hw hc ht hδ hd))).trans_eq ?_
  have hn := lineNormSq_nonneg k hw hc
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul,
    ← ENNReal.ofReal_mul (by positivity), ← (lineNormSq_spec (Nat.cast_nonneg k) hw hc).2,
    ← ENNReal.ofReal_mul (by positivity), mul_assoc]

end Strauss.Ten
