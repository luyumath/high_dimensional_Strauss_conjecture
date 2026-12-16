module

public import Strauss.Ten.RegUniform
public import Strauss.Ten.Vendor.TauCeti.MeasureTheory.Function.LpSeminorm.FiniteProduct

/-! Hölder with the exact derivative orders in the integer case of Lemma 5.A5. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal
open Finset

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {ι : Type*} [Fintype ι] {k : ℕ} {d : ι → ℕ} {w : ℝ → ℝ} {M : ℝ}

theorem sum_deriv_fractions (hk : 0 < k) (hsum : ∑ i, d i = k) :
    ∑ i, (d i : ℝ) / (2 * k) = 1 / 2 := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  rw [← sum_div, ← Nat.cast_sum, hsum]
  field_simp

theorem holder_deriv_indices (hk : 0 < k) (hd : ∀ i, 0 < d i) (hsum : ∑ i, d i = k) :
    ∑ i, (ENNReal.ofReal (2 * (k : ℝ) / d i))⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  calc
    _ = ∑ i, ENNReal.ofReal ((d i : ℝ) / (2 * k)) := by
      refine sum_congr rfl fun i _ ↦ ?_
      have := hd i
      rw [← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (by intros; positivity), sum_deriv_fractions hk hsum,
        one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

theorem eLpNorm_deriv_factor (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {q : ℝ} (hq : 0 < q) (hM : 0 ≤ M) (j : ℕ)
    (h : ∫ x, |iteratedDeriv j w x| ^ q ≤ M) :
    eLpNorm (iteratedDeriv j w) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal (M ^ (1 / q)) := by
  have hmeas := (hw.continuous_iteratedDeriv j (by simp)).aestronglyMeasurable
    (μ := (volume : Measure ℝ))
  have he := ofReal_integral_eq_lintegral_ofReal (integrable_derivPower hw hc j hq)
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq).ne'
    ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hq.le,
    ← ENNReal.ofReal_rpow_of_nonneg hM (by positivity)]
  simp only [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
  rw [← he]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) (by positivity)

theorem holder_deriv_product (hw : ContDiff ℝ ∞ w) (hk : 0 < k)
    (hd : ∀ i, 0 < d i) (hsum : ∑ i, d i = k) :
    eLpNorm (fun x ↦ ∏ i, iteratedDeriv (d i) w x) 2 volume ≤
      ∏ i, eLpNorm (iteratedDeriv (d i) w) (ENNReal.ofReal (2 * (k : ℝ) / d i)) volume := by
  have he := eLpNorm_prod_le volume (fun i ↦ iteratedDeriv (d i) w)
    (fun i ↦ ENNReal.ofReal (2 * (k : ℝ) / d i)) univ
    (fun i _ ↦ (hw.continuous_iteratedDeriv (d i) (by simp)).aestronglyMeasurable)
    (holder_deriv_indices hk hd hsum)
  rw [show (fun x ↦ ∏ i, iteratedDeriv (d i) w x) =
      (∏ i, iteratedDeriv (d i) w) from funext fun x ↦ (Finset.prod_apply x univ (fun i ↦ iteratedDeriv (d i) w)).symm]
  exact he

theorem deriv_factor_product_le (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hk : 0 < k) (hd : ∀ i, 0 < d i) (hsum : ∑ i, d i = k) (hM : 0 ≤ M)
    (hb : ∀ i, ∫ x, |iteratedDeriv (d i) w x| ^ (2 * (k : ℝ) / d i) ≤ M) :
    (∏ i, eLpNorm (iteratedDeriv (d i) w) (ENNReal.ofReal (2 * (k : ℝ) / d i)) volume) ≤
      ENNReal.ofReal √M := by
  calc
    _ ≤ ∏ i, ENNReal.ofReal (M ^ ((d i : ℝ) / (2 * k))) := by
      refine prod_le_prod fun i _ ↦ ?_
      have := hd i
      have hh := eLpNorm_deriv_factor hw hc (by positivity) hM _ (hb i)
      rwa [one_div, inv_div] at hh
    _ = _ := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.rpow_nonneg hM _),
        ← Real.rpow_sum_of_nonneg hM (by intros; positivity),
        sum_deriv_fractions hk hsum, Real.sqrt_eq_rpow]


theorem deriv_prod_sq_integral (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hk : 0 < k) (hd : ∀ i, 0 < d i) (hsum : ∑ i, d i = k) (hM : 0 ≤ M)
    (hb : ∀ i, ∫ x, |iteratedDeriv (d i) w x| ^ (2 * (k : ℝ) / d i) ≤ M) :
    ∫⁻ x, ENNReal.ofReal ((∏ i, |iteratedDeriv (d i) w x|)^2) ≤ ENNReal.ofReal M := by
  have h := (holder_deriv_product hw hk hd hsum).trans
    (deriv_factor_product_le hw hc hk hd hsum hM hb)
  have hct : Continuous (fun x ↦ ∏ i, iteratedDeriv (d i) w x) :=
    continuous_finsetProd _ (fun i _ ↦ hw.continuous_iteratedDeriv (d i) (by simp))
  have he := eLpNorm_rpow_eq (μ := volume) hct.aestronglyMeasurable
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs,
    abs_prod] at he
  simp only [ENNReal.ofReal_pow (prod_nonneg fun _ _ ↦ abs_nonneg _)]
  rw [← he]
  refine (pow_le_pow_left₀ (by positivity) h 2).trans_eq ?_
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hM]

theorem deriv_prod_interpolation (hk : 2 ≤ k) (hk' : k < 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w),
      eLpNorm w ⊤ volume ≤ 1 → ∀ {ι : Type} [Fintype ι] (d : ι → ℕ),
        (∀ i, 0 < d i) → ∑ i, d i = k →
        ∫⁻ x, ENNReal.ofReal ((∏ i, |iteratedDeriv (d i) w x|)^2) ≤
          ENNReal.ofReal (C * lineNormSq k hw hc) := by
  obtain ⟨C, hC, hb⟩ := real_interpolation (s := k) (by exact_mod_cast hk)
    (by exact_mod_cast hk')
  refine ⟨C, hC, fun {w} hw hc ht {ι} _ d hd hsum ↦ ?_⟩
  refine deriv_prod_sq_integral hw hc (by omega : 0 < k) hd hsum
    (mul_nonneg hC.le (lineNormSq_nonneg _ _ _)) fun i ↦ hb hw hc ht (d i) (hd i) ?_
  exact_mod_cast (single_le_sum (f := d) (fun j _ ↦ Nat.zero_le (d j)) (mem_univ i)).trans_eq hsum

end Strauss.Ten
