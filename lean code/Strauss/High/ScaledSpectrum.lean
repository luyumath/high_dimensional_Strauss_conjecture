module

public import Strauss.High.RealSpectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Equation (2.4) in the frequency convention of Mathlib. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n : ℕ} {f g : SpatialTest n} {t : ℝ} {x : Space n}

theorem dataSpectrum_scaled (f : SpatialTest n) (η : Space n) :
    dataSpectrum f ((2*Real.pi) • η) = (𝓕 (testSchwartz f)) η := by
  rw [dataSpectrum_apply, forwardRadian_eq]
  rfl

theorem waveSpectrum_scaled (f g : SpatialTest n) (t : ℝ) (η : Space n) :
    waveSpectrum (dataSpectrum f) (dataSpectrum g) t ((2*Real.pi) • η) =
    Real.cos (2*Real.pi*‖η‖*t) • (𝓕 (testSchwartz f)) η +
      (t*Real.sinc (2*Real.pi*‖η‖*t)) • (𝓕 (testSchwartz g)) η := by
  rw [waveSpectrum, norm_smul, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 2*Real.pi),
    dataSpectrum_scaled, dataSpectrum_scaled, Complex.real_smul, Complex.real_smul]

theorem spectrum_inversion (f g : SpatialTest n) (t : ℝ) (x : Space n) :
    inverseRadian (waveSpectrum (dataSpectrum f) (dataSpectrum g) t) x =
      𝓕⁻ ((fun η : Space n => Real.cos (2*Real.pi*‖η‖*t) • (𝓕 (testSchwartz f)) η +
        (t*Real.sinc (2*Real.pi*‖η‖*t)) • (𝓕 (testSchwartz g)) η) : Space n → ℂ) x := by
  rw [inverseRadian_eq]
  simp only [waveSpectrum_scaled]

end Strauss.High.Grid
end
