module

public import Strauss.Ten.PowerIntegral

/-! Lemma 5.A5(3). The normalized smooth-data conclusion for the two nonintegral ranges. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {p s : ℝ} {w : ℝ → ℝ}

theorem enorm_sq_le_eHsSq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (hs : 0 ≤ s) (f : FourierL2 V) : ‖f‖ₑ^2 ≤ eHsSq s f := by
  rw [← Rd.enorm_fourier_Lp_two f, Rd.enorm_sq_eq_lintegral, eHsSq]
  refine lintegral_mono fun η ↦ le_mul_of_one_le_left (by simp) ?_
  exact ENNReal.ofReal_one.symm.le.trans
    (ENNReal.ofReal_le_ofReal (one_le_pow₀ (one_le_weight hs η)))

theorem linePower_zero_order (hs : 0 ≤ s) (hp : 1 < p)
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (ht : eLpNorm w ⊤ volume ≤ 1) :
    ‖linePower (zero_lt_one.trans hp) hw hc‖ₑ^2 ≤ eHsSq s ((lineData hw hc).toLp 2) := by
  refine le_trans ?_ (enorm_sq_le_eHsSq hs _)
  rw [← ofReal_norm, ← ofReal_norm]
  exact pow_le_pow_left₀ (by simp) (ENNReal.ofReal_le_ofReal (linePower_norm_le hp hw hc ht)) _

theorem linePower_fourth (hs : 2 < s) (hs' : s < 4) (h3 : s ≠ 3)
    (hp : 1 < p) (hsp : s < p+1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w),
      eLpNorm w ⊤ volume ≤ 1 →
      fourthEnergy s (OrthonormalBasis.singleton Unit ℝ) (linePower (zero_lt_one.trans hp) hw hc) ≤
        ENNReal.ofReal K * eHsSq s ((lineData hw hc).toLp 2) := by
  have hp₀ := zero_lt_one.trans hp
  obtain ⟨K,hK,h⟩ := power_step_integral hs hs' h3 hsp
  refine ⟨1+K, by positivity, fun {w} hw hc ht ↦ ?_⟩
  have hm := ((continuous_absPower hp₀.le).comp hw.continuous).measurable
  rw [fourthEnergy_real_line s hm (linePower_ae hp₀ hw hc),
    ENNReal.ofReal_add zero_le_one hK.le, ENNReal.ofReal_one, add_mul, one_mul]
  exact add_le_add (linePower_zero_order (by linarith) hp hw hc ht) (h hw hc ht)

theorem scalar_fractional (hs : 2 < s) (hs' : s < 4) (h3 : s ≠ 3)
    (hp : 1 < p) (hsp : s < p+1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w),
      eLpNorm w ⊤ volume ≤ 1 →
      MemHs s (linePower (zero_lt_one.trans hp) hw hc) ∧
      eHsSq s (linePower (zero_lt_one.trans hp) hw hc) ≤
        ENNReal.ofReal C * eHsSq s ((lineData hw hc).toLp 2) := by
  have hs₀ : 0 < s := by linarith
  let b := OrthonormalBasis.singleton Unit ℝ
  obtain ⟨_,B,_,hB,hcmp⟩ := fourth_compare hs₀ hs' b
  obtain ⟨K,hK,h⟩ := linePower_fourth hs hs' h3 hp hsp
  refine ⟨B*K, mul_pos hB hK, fun {w} hw hc ht ↦ ?_⟩
  have hv := h hw hc ht
  have hm := (eHsSq_lt_top_iff s _).mpr (lineNormSq_spec hs₀.le hw hc).1
  refine ⟨(memHs_iff_fourth hs₀ hs' b _).mpr
    (hv.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm)), ?_⟩
  rw [ENNReal.ofReal_mul hB.le, mul_assoc]
  exact (hcmp _).2.trans (mul_le_mul' le_rfl hv)

end Strauss.Ten
