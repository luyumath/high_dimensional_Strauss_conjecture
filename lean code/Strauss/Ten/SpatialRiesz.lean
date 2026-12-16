module

public import Strauss.Ten.UnitFormula
public import Strauss.Ten.PowerReal
public import Strauss.Ten.TimeYoung
public import Strauss.Ten.Vendor.TauCompat.MeasureTheory.Integral.RieszThorin

/-! Spatial Riesz–Thorin interpolation with the exact time exponent of Lemma 5.A7. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open scoped ENNReal NNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)

def waveCost (a b : ℝ) := a ^ (1 - 2 / rho0 p h₂ h₃) * b ^ (2 / rho0 p h₂ h₃)

theorem waveCost_factor {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (v : ℝ) :
    (((a * ((1 + |v|)^4)⁻¹).toNNReal ^ (1 - 2 * (eRho0 p h₂ h₃)⁻¹.toReal) *
      b.toNNReal ^ (2 * (eRho0 p h₂ h₃)⁻¹.toReal) : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal (waveCost p h₂ h₃ a b * timeKernel p h₂ h₃ v) := by
  rw [← ENNReal.ofReal_coe_nnreal,NNReal.coe_mul,NNReal.coe_rpow,NNReal.coe_rpow,
    Real.coe_toNNReal _ (by positivity),Real.coe_toNNReal _ hb,ENNReal.toReal_inv,
    toReal_eRho0,Real.mul_rpow ha (by positivity),Real.inv_rpow (by positivity),
    ← Real.rpow_natCast_mul (by positivity),waveCost,timeKernel,timeDecay,Real.rpow_neg (by positivity)]
  norm_num only [Nat.cast_ofNat, div_eq_mul_inv]
  rw [mul_right_comm]

variable {χ : Space 10 → ℝ}

def IsWaveCut.interpCost (hc : IsWaveCut χ) :=
  waveCost p h₂ h₃ (2 ^ 4 * kernelControl χ) (1 + ‖hc.square.multiplier 0‖)

theorem IsWaveCut.interpCost_pos (hc : IsWaveCut χ) : 0 < hc.interpCost p h₂ h₃ := by
  have := kernelControl_pos χ
  unfold interpCost waveCost
  positivity

theorem IsWaveCut.ttstar_spatial (hc : IsWaveCut χ) (t τ : ℝ) {q : ℝ≥0∞}
    [q.HolderConjugate (eRho0 p h₂ h₃)] {f : L2 10} (hf : MemLp f q volume) :
    eLpNorm (hc.propagator t (ContinuousLinearMap.adjoint (hc.propagator τ) f))
      (eRho0 p h₂ h₃) volume ≤
        ENNReal.ofReal (hc.interpCost p h₂ h₃ * timeKernel p h₂ h₃ (t-τ)) *
          eLpNorm f q volume := by
  have ha : 0 ≤ 2 ^ 4 * kernelControl χ := mul_nonneg (by norm_num) (kernelControl_pos χ).le
  have hb : 0 ≤ 1 + ‖hc.square.multiplier 0‖ := by positivity
  rw [IsWaveCut.interpCost,← waveCost_factor p h₂ h₃ ha hb]
  apply (hc.propagator t ∘L ContinuousLinearMap.adjoint (hc.propagator τ)
    ).eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm _ _ (eRho0_gt p h₂ h₃).le f hf
  · exact fun _ hg ↦ hc.ttstar_top t τ hg
  · rw [hc.propagator_product,Real.coe_toNNReal _ hb]
    exact (hc.square.propagator_bound _).trans (le_add_of_nonneg_left zero_le_one)

end Strauss.Ten
