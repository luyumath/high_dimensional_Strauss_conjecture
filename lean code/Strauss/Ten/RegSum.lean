module

public import Strauss.Ten.RegAtom

/-! Uniform L² estimate of the integer derivative via the two types of summands. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Finset
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {w : ℝ → ℝ} {p δ μ x : ℝ} {k : ℕ}

theorem continuous_regTerm (p : ℝ) (hδ : 0 < δ) (hw : ContDiff ℝ ∞ w)
    (c : OrderedFinpartition k) : Continuous (regTerm p δ w c) :=
  (((contDiff_regPower hδ p).continuous_iteratedDeriv c.length (by simp)).comp
    hw.continuous).mul (continuous_finsetProd _ fun i _ ↦
      hw.continuous_iteratedDeriv (c.partSize i) (by simp))

theorem lintegral_scaled_bound {f g : ℝ → ℝ} {A B : ℝ} (hA : 0 ≤ A)
    (h : ∀ x, f x ≤ A * g x) (hb : ∫⁻ x, ENNReal.ofReal (g x) ≤ ENNReal.ofReal B) :
    ∫⁻ x, ENNReal.ofReal (f x) ≤ ENNReal.ofReal (A * B) := by
  rw [ENNReal.ofReal_mul hA]
  refine le_trans ?_ (mul_le_mul' le_rfl hb)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun x ↦ (ENNReal.ofReal_le_ofReal (h x)).trans_eq (ENNReal.ofReal_mul hA)

theorem regTerm_integral (hp : 1 < p) (hk : 2 ≤ k) (hk' : k < 4)
    (hkp : (k:ℝ) < p+1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w),
      eLpNorm w ⊤ volume ≤ 1 → ∀ {δ : ℝ}, 0 < δ → δ < 1 →
      ∀ c : OrderedFinpartition k, ∫⁻ x, ENNReal.ofReal (regTerm p δ w c x ^ 2) ≤
        ENNReal.ofReal (C * lineNormSq k hw hc) := by
  have hs : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have hs' : (k:ℝ) < 4 := by exact_mod_cast hk'
  obtain ⟨μ,_,hmp,hβ,hb,hμ,_⟩ := scalar_exponents hs hkp
  obtain ⟨_,D,_,hD,_,hW⟩ := zeroWeight_sobolev hs hs' hβ hb
  obtain ⟨C,hC,hP⟩ := deriv_prod_interpolation hk hk'
  have hR := regBound_pos p
  refine ⟨regBound p ^ 2 * (D+C), by positivity, fun {w} hw hc ht {δ} hδ hd c ↦ ?_⟩
  have ha := abs_le_of_top_le hw hc ht
  have hn := lineNormSq_nonneg k hw hc
  rw [mul_assoc]
  rcases c.length_le.eq_or_lt with he | hl
  · have h := (hW hw hc ht).2.1 δ hδ
    refine lintegral_scaled_bound (sq_nonneg _) (fun x ↦ regTerm_sq_top hδ hd
      (zero_lt_one.trans hμ) (lt_min_iff.mp hmp).1 (by omega) (by omega) (ha x) c he) ?_
    rw [← ofReal_integral_eq_lintegral_ofReal h.1 (ae_of_all _
      fun x ↦ div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (by positivity) _))]
    exact ENNReal.ofReal_le_ofReal (h.2.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC.le) hn))
  · refine lintegral_scaled_bound (sq_nonneg _) (fun x ↦ regTerm_sq_lower hδ hd
      hp hkp (by omega) (by omega) (ha x) c hl) ?_
    exact (hP hw hc ht c.partSize c.partSize_pos (PDE.Analysis.sum_partSize c)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD.le) hn))

theorem integral_sq_finite_sum {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) {B : ℝ}
    (hb : ∀ i, ∫⁻ x, ENNReal.ofReal (f i x ^ 2) ≤ ENNReal.ofReal B) :
    ∫⁻ x, ENNReal.ofReal ((∑ i, f i x)^2) ≤ ENNReal.ofReal ((Fintype.card ι:ℝ)^2 * B) := by
  have hsum : (∑ i, ∫⁻ x, ENNReal.ofReal (f i x ^ 2)) ≤
      (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal B := by
    simpa only [nsmul_eq_mul, card_univ] using sum_le_card_nsmul univ
      (fun i ↦ ∫⁻ x, ENNReal.ofReal (f i x ^ 2)) (ENNReal.ofReal B) (fun i _ ↦ hb i)
  rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, sq, mul_assoc]
  refine le_trans ?_ (mul_le_mul' le_rfl hsum)
  rw [← lintegral_finsetSum univ (fun i _ ↦ ((hf i).measurable.pow_const (2:ℕ)).ennreal_ofReal),
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun x ↦ (ENNReal.ofReal_le_ofReal
    (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i ↦ f i x))).trans_eq ?_
  rw [card_univ, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]

theorem regPower_deriv_integral (hp : 1 < p) (hk : 2 ≤ k) (hk' : k < 4)
    (hkp : (k:ℝ) < p+1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w),
      eLpNorm w ⊤ volume ≤ 1 → ∀ {δ : ℝ}, 0 < δ → δ < 1 →
      ∫⁻ x, ENNReal.ofReal (iteratedDeriv k (regPower p δ ∘ w) x ^ 2) ≤
        ENNReal.ofReal (C * lineNormSq k hw hc) := by
  obtain ⟨C,hC,h⟩ := regTerm_integral hp hk hk' hkp
  have hcard : 0 < Fintype.card (OrderedFinpartition k) :=
    Fintype.card_pos_iff.mpr ⟨OrderedFinpartition.atomic k⟩
  refine ⟨(Fintype.card (OrderedFinpartition k):ℝ)^2 * C, by positivity,
    fun {w} hw hc ht {δ} hδ hd ↦ ?_⟩
  simp_rw [regTerm_sum p hδ hw k]
  rw [mul_assoc]
  exact integral_sq_finite_sum _ (continuous_regTerm p hδ hw) (h hw hc ht hδ hd)

end Strauss.Ten
