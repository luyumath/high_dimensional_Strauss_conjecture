module

public import Strauss.Ten.BandMixed

/-! The finite sum in 5.A9, with the two data energies separated before summation. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open scoped NNReal

namespace Strauss.Ten
open Strauss.Free



def bandEnergy (h k : L2 10) (j : ℤ) : ℝ≥0∞ :=
  (ENNReal.ofReal (dyad j) * ‖homPart j h‖ₑ)^2 + ‖homPart j k‖ₑ^2

theorem finite_add_sq {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    (a + b)^2 ≤ 2 * (a^2 + b^2) := by
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  exact_mod_cast (add_sq_le (a := a) (b := b))

theorem waveMixed_mono {μ ν : Measure ℝ} (h : μ ≤ ν) (G : ℝ → L2 10) (a r : ℝ≥0∞) :
    waveMixed G a r μ ≤ waveMixed G a r ν := eLpNorm_mono_measure _ h

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)

def bandPrice : ℝ≥0∞ :=
  ENNReal.ofReal bandConstant ^ 2 * ((annularCost p h₂ h₃ : ℝ≥0∞) ^ 2 * 2)

theorem bandPrice_ne_top : bandPrice p h₂ h₃ ≠ ⊤ := by
  unfold bandPrice
  finiteness

theorem annularWave_sq (h k : L2 10) (j : ℤ) :
    waveMixed (annularWave h k j) (ENNReal.ofReal p) (eRho0 p h₂ h₃) volume ^ 2 ≤
      ((annularCost p h₂ h₃ : ℝ≥0∞) ^ 2 * 2) * bandEnergy h k j := by
  refine (pow_le_pow_left₀ bot_le (annularWave_mixed p h₂ h₃ h k j) 2).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_right (finite_add_sq (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top)
    eNorm_ne_top) _

theorem annularWave_sum_sq (h k : L2 10) (s : Finset ℤ) {μ : Measure ℝ} (hμ : μ ≤ volume) :
    waveMixed (fun t ↦ ∑ j ∈ s, annularWave h k j t) (ENNReal.ofReal p)
      (eRho0 p h₂ h₃) μ ^ 2 ≤ bandPrice p h₂ h₃ * ∑ j ∈ s, bandEnergy h k j := by
  have hw := (waveMixed_mono hμ _ _ _).trans (annularWave_sum p h₂ h₃ h k s)
  refine (pow_le_pow_left₀ bot_le hw 2).trans ?_
  rw [mul_pow,one_div,← ENNReal.rpow_two (_ ^ (_ : ℝ)),ENNReal.rpow_inv_rpow two_ne_zero,
    bandPrice,mul_assoc,Finset.mul_sum s (bandEnergy h k)]
  exact mul_le_mul_right (Finset.sum_le_sum fun j _ ↦ annularWave_sq p h₂ h₃ h k j) _

end Strauss.Ten
