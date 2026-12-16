module

public import Strauss.Ten.WaveSquare
public import Strauss.Ten.Vendor.TauCompat.MeasureTheory.Function.Lp.MixedNorm

/-! Time duality on bounded intervals in 5.A7, including the endpoint p = 2. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Set Filter
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)
variable {χ : Space 10 → ℝ}

def IsWaveCut.unitCost (hc : IsWaveCut χ) : ℝ≥0∞ := hc.ttCost p h₂ h₃ ^ (2⁻¹ : ℝ)

theorem IsWaveCut.unitCost_ne_top (hc : IsWaveCut χ) : hc.unitCost p h₂ h₃ ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg (by positivity) (hc.ttCost_ne_top p h₂ h₃)

variable {b q : ℝ≥0∞} [(ENNReal.ofReal p).HolderConjugate b]
  [(eRho0 p h₂ h₃).HolderConjugate q] {G : ℝ → L2 10} {S : Set ℝ}

theorem IsWaveCut.adjoint_bound (hc : IsWaveCut χ) (hS : MeasurableSet S)
    (hG : IntegrableOn G S volume) :
    ‖hc.adjointIntegral G (volume.restrict S)‖ₑ ≤
      hc.unitCost p h₂ h₃ * waveMixed G b q (volume.restrict S) := by
  rw [← ENNReal.rpow_le_rpow_iff (z := 2) two_pos,ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
    IsWaveCut.unitCost,← ENNReal.rpow_mul,inv_mul_cancel₀ two_ne_zero,ENNReal.rpow_one,
    ENNReal.rpow_two,ENNReal.rpow_two]
  exact hc.adjoint_square_bound p h₂ h₃ hS hG

theorem IsWaveCut.unit_pair (hc : IsWaveCut χ) (hS : MeasurableSet S)
    (hG : IntegrableOn G S volume) (f : L2 10) :
    ‖∫ t in S, inner ℂ (hc.propagator t f) (G t)‖ₑ ≤
      hc.unitCost p h₂ h₃ * ‖f‖ₑ * waveMixed G b q (volume.restrict S) := by
  rw [← hc.adjoint_pairing hG,mul_comm (hc.unitCost p h₂ h₃),mul_assoc]
  exact (eNorm_inner_le_eNorm _ _).trans
    (mul_le_mul_right (hc.adjoint_bound p h₂ h₃ hS hG) _)

theorem IsWaveCut.unit_restrict (hc : IsWaveCut χ) (hS : MeasurableSet S) (f : L2 10) :
    waveMixed (fun t ↦ hc.propagator t f) (ENNReal.ofReal p) (eRho0 p h₂ h₃)
      (volume.restrict S) ≤ hc.unitCost p h₂ h₃ * ‖f‖ₑ := by
  have hp : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal p).conjExponent :=
    .conjExponent (ENNReal.one_lt_two.le.trans (time_two_le p h₂))
  have hr : (eRho0 p h₂ h₃).HolderConjugate (eRho0 p h₂ h₃).conjExponent :=
    .conjExponent (ENNReal.one_lt_two.le.trans (eRho0_gt p h₂ h₃).le)
  refine AEStronglyMeasurable.eLpNorm_eLpNorm_le_of_forall_enorm_integral_inner_le
    (𝕜 := ℂ) (q' := (ENNReal.ofReal p).conjExponent) (r' := (eRho0 p h₂ h₃).conjExponent)
    ENNReal.ofReal_ne_top (eRho0_ne_top p h₂ h₃) (eRho0_gt p h₂ h₃).le
    (hc.continuous_propagator f).aestronglyMeasurable ?_
  intro G hG _
  exact hc.unit_pair p h₂ h₃ (b := (ENNReal.ofReal p).conjExponent)
    (q := (eRho0 p h₂ h₃).conjExponent) hS hG f

end Strauss.Ten
