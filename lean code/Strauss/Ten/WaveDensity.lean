module

public import Strauss.Ten.RadialDecay
public import Strauss.Ten.AngularDecay

/-! The kernel in physical frequency coordinates, its absolute bound and the two polar phases. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Set Metric PDE.Analysis

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


def waveDensity (χ : Space 10 → ℝ) (v : ℝ) (x ξ : Space 10) : ℂ :=
  Complex.exp (((⟪x,ξ⟫ + v * ‖ξ‖ : ℝ) : ℂ) * Complex.I) * ((χ ξ ^ 2 : ℝ) : ℂ)

def waveFactor : ℝ := ((2 * Real.pi)^10)⁻¹

def waveKernel (χ : Space 10 → ℝ) (v : ℝ) (x : Space 10) : ℂ :=
  (waveFactor : ℂ) * ∫ ξ, waveDensity χ v x ξ

theorem waveFactor_pos : 0 < waveFactor := by unfold waveFactor; positivity

variable {χ : Space 10 → ℝ}

theorem IsWaveCut.density_integrable (hc : IsWaveCut χ) (v : ℝ) (x : Space 10) :
    Integrable (waveDensity χ v x) volume := by
  have hc' : Continuous χ := hc.smooth.continuous
  have h : Continuous (waveDensity χ v x) := by unfold waveDensity; fun_prop
  have he := hc.compact.comp_left (g := fun r : ℝ ↦ ((r ^ 2 : ℝ) : ℂ)) (by simp)
  exact h.integrable_of_hasCompactSupport (he.mul_left
    (f := fun ξ ↦ Complex.exp (((⟪x,ξ⟫ + v * ‖ξ‖ : ℝ) : ℂ) * Complex.I)))

theorem norm_waveDensity (χ : Space 10 → ℝ) (v : ℝ) (x ξ : Space 10) :
    ‖waveDensity χ v x ξ‖ = χ ξ ^ 2 := by
  rw [waveDensity,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]

theorem norm_waveKernel (χ : Space 10 → ℝ) (v : ℝ) (x : Space 10) :
    ‖waveKernel χ v x‖ = waveFactor * ‖∫ ξ, waveDensity χ v x ξ‖ := by
  rw [waveKernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos waveFactor_pos]

theorem waveKernel_absolute (χ : Space 10 → ℝ) (v : ℝ) (x : Space 10) :
    ‖waveKernel χ v x‖ ≤ waveFactor * ∫ ξ, χ ξ ^ 2 := by
  rw [norm_waveKernel]
  apply mul_le_mul_of_nonneg_left _ waveFactor_pos.le
  exact (norm_integral_le_integral_norm _).trans_eq (by simp only [norm_waveDensity])

theorem IsWaveCut.density_radial (hc : IsWaveCut χ) (v : ℝ) (x : Space 10)
    {r : ℝ} (hr : 0 < r) (ω : Directions 10) :
    r ^ 9 • waveDensity χ v x (r • (ω : Space 10)) =
      oscillation (v + ⟪x,(ω : Space 10)⟫) r * (waveAmp χ r : ℂ) := by
  simp only [waveDensity,inner_smul_right,norm_smul,mem_sphere_zero_iff_norm.mp ω.property,
    mul_one,Real.norm_eq_abs,abs_of_pos hr,hc.profile,Complex.real_smul,oscillation,waveAmp]
  rw [show r * ⟪x,(ω : Space 10)⟫ + v * r = (v + ⟪x,(ω : Space 10)⟫) * r by ring,
    Complex.ofReal_mul (r ^ 9)]
  ring

theorem IsWaveCut.density_angular (hc : IsWaveCut χ) (v : ℝ) (x : Space 10)
    {r : ℝ} (hr : 0 < r) (ω : Directions 10) :
    r ^ 9 • waveDensity χ v x (r • (ω : Space 10)) =
      (oscillation v r * (waveAmp χ r : ℂ)) * oscillation r ⟪x,(ω : Space 10)⟫ := by
  rw [hc.density_radial v x hr ω]
  unfold oscillation
  rw [add_mul,mul_comm ⟪x,(ω : Space 10)⟫ r,Complex.ofReal_add,add_mul,Complex.exp_add]
  ring

end Strauss.Ten
