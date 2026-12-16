module

public import Strauss.Ten.TaylorShift

/-! Lemma 5.A4. The two Tonelli interchanges and the scaled product formula. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {w : ℝ → ℝ} {m : ℕ} {s : ℝ}

def taylorIntegrand (s : ℝ) (m : ℕ) (w : ℝ → ℝ) (l x h : ℝ) : ℝ :=
  |taylorError m w x (l * h)| ^ 2 / h ^ (1 + 2 * s)

theorem continuous_taylorError (m : ℕ) (hw : ContDiff ℝ ∞ w) :
    Continuous (Function.uncurry (taylorError m w)) := by
  unfold Function.uncurry taylorError taylorAt
  refine (hw.continuous.comp (continuous_fst.add continuous_snd)).sub ?_
  refine continuous_finsetSum _ fun j _ ↦ ?_
  exact (((hw.continuous_iteratedDeriv j (by simp)).comp continuous_fst).mul
    (continuous_snd.pow j)).div_const _

theorem measurable_taylorIntegrand (s : ℝ) (m : ℕ) (hw : ContDiff ℝ ∞ w) (l : ℝ) :
    Measurable (Function.uncurry (taylorIntegrand s m w l)) := by
  have he := (continuous_taylorError m hw).comp
    (continuous_fst.prodMk (continuous_const.mul continuous_snd) :
      Continuous fun p : ℝ × ℝ ↦ (p.1, l * p.2))
  exact ((he.abs.pow 2).measurable).div (measurable_snd.pow_const _)

def taylorFrequency (s : ℝ) (m : ℕ) (f : 𝓢(ℝ, ℂ)) (l h η : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (‖taylorPhase m (h * (l * lineFreq η))‖ ^ 2) *
    ENNReal.ofReal (h ^ (-1 - 2*s))) * ‖𝓕 f η‖ₑ ^ 2

theorem measurable_taylorFrequency (s : ℝ) (m : ℕ) (f : 𝓢(ℝ, ℂ)) (l : ℝ) :
    Measurable (Function.uncurry (taylorFrequency s m f l)) := by
  have hr : Continuous (fun p : ℝ × ℝ ↦ p.1 * (l * lineFreq p.2)) := by
    unfold lineFreq
    fun_prop
  have hp := ((continuous_taylorPhase m).comp hr).norm.measurable.pow_const 2
  have hf := ((𝓕 f).continuous.measurable.comp (measurable_snd (α := ℝ))).eNorm.pow_const 2
  exact ((ENNReal.measurable_ofReal.comp hp).mul
    (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _))).mul hf

theorem taylor_step_integral (s : ℝ) (m : ℕ) (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) (l : ℝ) {h : ℝ} (hh : 0 < h) :
    (∫⁻ x, ENNReal.ofReal (taylorIntegrand s m w l x h)) =
      ∫⁻ η, taylorFrequency s m (lineData hw hc) l h η := by
  simp only [taylorIntegrand, div_eq_mul_inv, ← Real.rpow_neg hh.le,
    show -(1 + 2*s) = -1 - 2*s by ring, ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, taylor_plancherel m hw hc,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun η ↦ ?_
  rw [taylorFrequency, mul_assoc l, mul_left_comm l h, mul_right_comm]

theorem taylor_frequency_integral (hs : 0 < s) (m : ℕ) (f : 𝓢(ℝ, ℂ))
    {l : ℝ} (hl : 0 ≤ l) (η : ℝ) :
    (∫⁻ h in Ioi (0 : ℝ), taylorFrequency s m f l h η) =
      (ENNReal.ofReal (l ^ (2 * s)) * phaseRemainderIntegral s m) *
        (ENNReal.ofReal (|lineFreq η| ^ (2*s)) * ‖𝓕 f η‖ₑ ^ 2) := by
  unfold taylorFrequency
  rw [lintegral_mul_const' _ _ (ENNReal.pow_ne_top eNorm_ne_top), phaseRemainder_scale hs,
    abs_mul, abs_of_nonneg hl, Real.mul_rpow hl (abs_nonneg _),
    ENNReal.ofReal_mul (Real.rpow_nonneg hl _)]
  ac_rfl

def lineHomogeneousSq (s : ℝ) (f : 𝓢(ℝ, ℂ)) : ℝ≥0∞ :=
  ∫⁻ η, ENNReal.ofReal (|lineFreq η| ^ (2*s)) * ‖𝓕 f η‖ₑ ^ 2

theorem taylor_product (hm : (m : ℝ) < s) (hs : s < (m : ℝ) + 1)
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) {l : ℝ} (hl : 0 ≤ l) :
    (∫⁻ x, ∫⁻ h in Ioi (0 : ℝ), ENNReal.ofReal (taylorIntegrand s m w l x h)) =
      ENNReal.ofReal (l ^ (2*s)) * phaseRemainderIntegral s m *
        lineHomogeneousSq s (lineData hw hc) := by
  have hs0 := lt_of_le_of_lt (Nat.cast_nonneg m) hm
  have hmf : Measurable (Function.uncurry fun x h ↦
      ENNReal.ofReal (taylorIntegrand s m w l x h)) :=
    ENNReal.measurable_ofReal.comp (measurable_taylorIntegrand s m hw l)
  rw [lintegral_lintegral_swap hmf.aemeasurable]
  calc
    _ = ∫⁻ h in Ioi (0 : ℝ), ∫⁻ η, taylorFrequency s m (lineData hw hc) l h η := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with h hh
      exact taylor_step_integral s m hw hc l hh
    _ = _ := by
      rw [lintegral_lintegral_swap (measurable_taylorFrequency s m _ l).aemeasurable,
        lineHomogeneousSq, ← lintegral_const_mul' _ _
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (phaseRemainderIntegral_lt_top hm hs).ne)]
      exact lintegral_congr (taylor_frequency_integral hs0 m _ hl)

theorem lineHomogeneousSq_le (hs : 0 ≤ s) (f : 𝓢(ℝ, ℂ)) :
    lineHomogeneousSq s f ≤ eHsSq s (f.toLp 2) := by
  rw [lineHomogeneousSq, eHsSq_schwartz]
  refine lintegral_mono fun η ↦ mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [weight_sq_eq, rpow_double (abs_nonneg _), lineFreq, smul_eq_mul, Real.norm_eq_abs]
  exact Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_left zero_le_one) hs

end Strauss.Ten
