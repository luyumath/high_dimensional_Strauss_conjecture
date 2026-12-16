module

public import Strauss.High.WaveAmplitude
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The free wave multiplier, with its value at frequency zero. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open scoped SchwartzMap RealInnerProductSpace
variable {n k D : ℕ} {N t r R : ℝ} {x : Space n} {F G : 𝓢(Space n, ℂ)}
variable {s : ℂ} {j : ℤ}


def waveSpectrum (F G : 𝓢(Space n, ℂ)) (t : ℝ) (ξ : Space n) : ℂ :=
  (Real.cos (‖ξ‖*t) : ℂ) * F ξ + (↑(t*Real.sinc (‖ξ‖*t)) : ℂ) * G ξ

theorem waveSpectrum_zero (F G : 𝓢(Space n, ℂ)) (t : ℝ) :
    waveSpectrum F G t 0 = F 0 + (t:ℂ)*G 0 := by
  simp [waveSpectrum]

theorem waveSpectrum_of_ne (F G : 𝓢(Space n, ℂ)) (t : ℝ) {ξ : Space n} (hξ : ξ ≠ 0) :
    waveSpectrum F G t ξ =
      (Real.cos (t*‖ξ‖) : ℂ) * F ξ + (↑(Real.sin (t*‖ξ‖)/‖ξ‖) : ℂ) * G ξ := by
  rw [waveSpectrum, Real.mul_sinc_mul_of_ne_zero (norm_ne_zero_iff.mpr hξ), mul_comm ‖ξ‖ t]

theorem waveSpectrum_integrable (F G : 𝓢(Space n, ℂ)) (t : ℝ) :
    Integrable (waveSpectrum F G t) := by
  have hξ : Continuous (fun ξ : Space n => ‖ξ‖ * t) := continuous_norm.mul continuous_const
  have hc : Continuous (waveSpectrum F G t) :=
    ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp hξ)).mul F.continuous).add
      ((Complex.continuous_ofReal.comp (continuous_const.mul
        (Real.continuous_sinc.comp hξ))).mul G.continuous)
  have hi : Integrable (fun ξ => ‖F ξ‖ + |t| * ‖G ξ‖) :=
    F.integrable.norm.add (G.integrable.norm.const_mul _)
  refine hi.mono' hc.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
  unfold waveSpectrum
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _)
      (Real.abs_sinc_le_one _)) (norm_nonneg _))

end Strauss.High.Grid
end
