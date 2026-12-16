module

public import Strauss.Ten.TenPaths
public import Strauss.Ten.Vendor.TauCeti.MeasureTheory.Integral.MeanInequalities
public import Strauss.Free.Vendor.FunctionSpaces.Analysis.Lp.LintegralForm

/-! Time Hölder with the conjugate exponents p/(p−1) and p in the difference estimate. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable (p : ℝ) (h₂ : 2 ≤ p) {μ : Measure ℝ}

include h₂

theorem time_conjugate : Real.HolderConjugate (p / (p-1)) (ENNReal.ofReal p).toReal := by
  rw [ENNReal.toReal_ofReal (two_pos.trans_le h₂).le]
  exact ((Real.holderConjugate_iff_eq_conjExponent (one_lt_two.trans_le h₂)).mpr rfl).symm

theorem time_holder {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {u z : ℝ → E} {g : ℝ → F} (hu : AEStronglyMeasurable u μ)
    (hz : AEStronglyMeasurable z μ) (hg : AEStronglyMeasurable g μ) :
    (∫⁻ t, (‖u t‖ₑ + ‖z t‖ₑ) ^ (p-1) * ‖g t‖ₑ ∂μ) ≤
      (eLpNorm u (ENNReal.ofReal p) μ + eLpNorm z (ENNReal.ofReal p) μ) ^ (p-1) *
        eLpNorm g (ENNReal.ofReal p) μ := by
  have hp : 0 < p := two_pos.trans_le h₂
  have hm : 0 < p-1 := sub_pos.mpr (one_lt_two.trans_le h₂)
  have h := TauCeti.lintegral_ofReal_rpow_mul_eNorm_le
    (hu.norm.add hz.norm).aemeasurable hg (time_conjugate p h₂)
    (show (p-1) * (p / (p-1)) = p by field_simp)
  simp only [Pi.add_apply, ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    ofReal_norm] at h
  have ha := eLpNorm_rpow_eq_lintegral (timeExponent_pos p h₂).ne' ENNReal.ofReal_ne_top
    (hu.eNorm.add hz.eNorm)
  simp only [Pi.add_apply,ENNReal.toReal_ofReal hp.le] at ha
  refine h.trans (mul_le_mul_left ?_ _)
  rw [← ha,← ENNReal.rpow_mul,show p * (p / (p-1))⁻¹ = p-1 by rw [inv_div]; field_simp]
  refine ENNReal.rpow_le_rpow ?_ hm.le
  rw [← eLpNorm_eNorm u hu,← eLpNorm_eNorm z hz]
  exact eLpNorm_add_le (one_le_two.trans (time_two_le p h₂))

end Strauss.Ten
