module

public import Strauss.Ten.SliceEnergy
public import Strauss.Free.Vendor.FunctionSpaces.Analysis.Lp.LintegralForm

/-! Hölder for the squared powers with exactly the two exponents in §5.1. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

variable {p x y : ℝ}

theorem power_holder_indices (hx : 2 < x)
    (he : (p-1)/y + 1/x = 1/2) :
    1 < y / (2*(p-1)) ∧ 1 < x / 2 ∧
      Real.HolderConjugate (y / (2*(p-1))) (x/2) := by
  have hx' : 1 < x/2 := by linarith
  have he' : (x/2)⁻¹ + (y / (2*(p-1)))⁻¹ = 1 := by
    rw [inv_div,inv_div]
    linear_combination 2 * he
  have hc : Real.HolderConjugate (x/2) (y/(2*(p-1))) :=
    Real.holderConjugate_iff.mpr ⟨hx',he'⟩
  exact ⟨(Real.holderConjugate_iff.mp hc.symm).1,hx',hc.symm⟩

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {r r₀ r₁ : ℝ≥0∞} {A B : X → ℝ≥0∞}

theorem holder_power_integral (hr : r ≠ 0) (ht : r ≠ ⊤) (hx : 0 < x) (hA : Measurable A) :
    (∫⁻ w, (A w ^ x) ^ (r.toReal/x) ∂μ) ^ (1 / (r.toReal/x)) =
      eLpNorm A r μ ^ x := by
  have hr' := ENNReal.toReal_pos hr ht
  have hm : x * (r.toReal/x) = r.toReal := by field_simp
  have hu : r.toReal * (1 / (r.toReal/x)) = x := by field_simp
  simp_rw [← ENNReal.rpow_mul, hm]
  rw [← eLpNorm_rpow_eq_lintegral hr ht hA.aemeasurable, ← ENNReal.rpow_mul, hu]

theorem power_holder (hr : 2 < r₀) (hr' : 2 < r₁) (ht : r₀ ≠ ⊤) (ht' : r₁ ≠ ⊤)
    (hp : 1 < p) (he : (p-1) / r₁.toReal + 1 / r₀.toReal = 1/2)
    (hA : Measurable A) (hB : Measurable B) :
    (∫⁻ w, (A w ^ (p-1) * B w) ^ 2 ∂μ) ≤ (eLpNorm A r₁ μ ^ (p-1) * eLpNorm B r₀ μ) ^ 2 := by
  have hx : 2 < r₀.toReal := by
    simpa only [ENNReal.toReal_ofNat] using
      (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top ht).mpr hr
  have h₀ : r₀ ≠ 0 := (lt_trans (by norm_num) hr).ne'
  have h₁ : r₁ ≠ 0 := (lt_trans (by norm_num) hr').ne'
  obtain ⟨_,_,h⟩ := power_holder_indices hx he
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq μ h
    (hA.pow_const (2*(p-1))).aemeasurable (hB.pow_const (2:ℝ)).aemeasurable
  rw [holder_power_integral h₁ ht' (by linarith : 0 < 2*(p-1)) hA,
    holder_power_integral h₀ ht two_pos hB] at hh
  simp only [Pi.mul_apply, mul_comm 2 (p-1), ENNReal.rpow_mul, ENNReal.rpow_two] at hh
  simp_rw [mul_pow]
  exact hh

end Strauss.Ten
