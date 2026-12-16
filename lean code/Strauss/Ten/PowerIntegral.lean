module

public import Strauss.Ten.ChargeIntegral
public import Strauss.Ten.Fourth

/-! Lemma 5.A5(3). Integrate over the base point and identify the physical fourth differences. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {p s : ℝ} {w : ℝ → ℝ}

theorem fourthEnergy_real_line (s : ℝ) {f : FourierL2 ℝ} (hw : Measurable w)
    (hf : ⇑f =ᵐ[volume] fun x ↦ (w x : ℂ)) :
    fourthEnergy s (OrthonormalBasis.singleton Unit ℝ) f = ‖f‖ₑ^2 +
      ∫⁻ x, stepMass s (Ioo 0 1) (fun h ↦ (fwdDiff h)^[4] w x) := by
  let g : ℝ → ℂ := fun x ↦ (w x : ℂ)
  let F : ℝ → ℝ → ℝ≥0∞ := fun x h ↦
    ‖Rd.higherDiff 4 h g x‖ₑ^2 * ENNReal.ofReal (h^(-1-2*s))
  have hm : Measurable (Function.uncurry F) :=
    ((Rd.measurable_enorm_higherDiff_uncurry (Complex.continuous_ofReal.measurable.comp hw) 4).pow_const
        (2:ℕ)).mul ((measurable_snd.pow_const (-1-2*s)).ennreal_ofReal)
  rw [fourthEnergy_line s hf]
  congr 1
  calc
    _ = ∫⁻ h in Ioo (0:ℝ) 1, ∫⁻ x, F x h := by
      exact lintegral_congr fun _ ↦ (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ x, ∫⁻ h in Ioo (0:ℝ) 1, F x h :=
      (lintegral_lintegral_swap (f := F) hm.aemeasurable).symm
    _ = _ := by
      refine lintegral_congr fun x ↦ lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem (μ := volume)
        (measurableSet_Ioo (a := (0:ℝ)) (b := 1))] with h hh
      dsimp only [F,g]
      rw [higherDiff_real, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs, ← ENNReal.ofReal_mul (sq_nonneg _),
        show -1-2*s = -(1+2*s) by ring, Real.rpow_neg hh.1.le, div_eq_mul_inv]

theorem power_step_integral (hs : 2 < s) (hs' : s < 4) (h3 : s ≠ 3)
    (hsp : s < p+1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w),
      eLpNorm w ⊤ volume ≤ 1 →
      (∫⁻ x, stepMass s (Ioo 0 1) (fourthStep p w x)) ≤
        ENNReal.ofReal K * eHsSq s ((lineData hw hc).toLp 2) := by
  have hs₀ : 0 < s := by linarith
  obtain ⟨μ,_,hμ,hβ,hβ',hμ₁,hμ₂⟩ := scalar_exponents hs.le hsp
  obtain ⟨hμp,hμs⟩ := lt_min_iff.mp hμ
  obtain ⟨hm₀,hm₃,_⟩ := scalar_orders hs.le hs'
  obtain ⟨hm,hms⟩ := taylor_order hs hs' h3
  obtain ⟨K,hK,h⟩ := pointCharge_integral hs.le hs' hβ hβ' hm hms
  have hC := stepConst_pos hs₀ hs' hμ₂ hμs p
  refine ⟨stepConst s p μ * K, mul_pos hC hK, fun {w} hw hc ht ↦ ?_⟩
  have hae := stepMass_ae hs₀ hs' hμ₂ hμ₁ hμs hμp (by omega : 1 ≤ ⌊s⌋₊)
    hm₃ hw (abs_le_of_top_le hw hc ht)
  have hi := h hw hc ht
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (stepConst s p μ) * pointCharge s (2*(s-μ)) ⌊s⌋₊ w x := by
      refine lintegral_mono_ae ?_
      filter_upwards [hae] with x hx
      exact (stepMass_mono_set s _ Ioo_subset_Ioi_self).trans hx
    _ ≤ ENNReal.ofReal (stepConst s p μ) * ENNReal.ofReal (K * lineNormSq s hw hc) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul' le_rfl hi
    _ = _ := by rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul hK.le, mul_assoc,
      (lineNormSq_spec hs₀.le hw hc).2]

end Strauss.Ten
