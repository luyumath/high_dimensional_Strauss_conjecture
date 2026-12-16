module

public import Strauss.High.AnnulusIntegral
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fourier and inverse Fourier integrals in radian variables, in all dimensions. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open scoped FourierTransform RealInnerProductSpace
variable {n : ℕ} {F : Space n → ℂ}

def inversePhase (x ξ : Space n) : ℂ := Complex.exp ((⟪ξ,x⟫ : ℝ) * Complex.I)

theorem inversePhase_norm (x ξ : Space n) : ‖inversePhase x ξ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem inversePhase_integrable (hi : Integrable F) (x : Space n) :
    Integrable (fun ξ => inversePhase x ξ * F ξ) := by
  have hc : Continuous (inversePhase x) :=
    (Complex.continuous_ofReal.comp
      (continuous_id.inner (𝕜 := ℝ) continuous_const)).mul continuous_const |>.cexp
  refine hi.mono (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (ae_of_all _ fun ξ => ?_)
  rw [norm_mul, inversePhase_norm, one_mul]

def inverseRadian (F : Space n → ℂ) (x : Space n) : ℂ :=
  ((2*Real.pi)^n : ℝ)⁻¹ • ∫ ξ, inversePhase x ξ * F ξ

theorem inverseRadian_eq (F : Space n → ℂ) (x : Space n) :
    inverseRadian F x = 𝓕⁻ (fun η => F ((2*Real.pi) • η)) x := by
  rw [inverseRadian, Real.fourierInv_eq']
  have he := Measure.integral_comp_smul_of_nonneg volume
    (fun ξ => inversePhase x ξ * F ξ) (2*Real.pi) (hR := by positivity)
  rw [show Module.finrank ℝ (Space n) = n from finrank_euclideanSpace_fin] at he
  rw [← he]
  congr 1
  funext η
  rw [inversePhase, real_inner_smul_left, smul_eq_mul]

def forwardRadian (F : Space n → ℂ) (ξ : Space n) : ℂ :=
  ∫ x, Complex.exp ((-⟪x,ξ⟫ : ℝ) * Complex.I) * F x

theorem forwardRadian_eq (F : Space n → ℂ) (η : Space n) :
    forwardRadian F ((2*Real.pi) • η) = 𝓕 F η := by
  rw [forwardRadian, Real.fourier_eq']
  congr 1
  funext x
  rw [real_inner_smul_right, neg_mul, neg_mul, smul_eq_mul]

theorem inverseRadian_forward (hc : Continuous F) (hf : Integrable F)
    (hi : Integrable (forwardRadian F)) (x : Space n) :
    inverseRadian (forwardRadian F) x = F x := by
  have hi' := hi.comp_smul (by positivity : 2*Real.pi ≠ 0)
  have he : (fun η => forwardRadian F ((2*Real.pi) • η)) = 𝓕 F :=
    funext (forwardRadian_eq F)
  rw [inverseRadian_eq, he]
  exact congrFun (hc.fourierInv_fourier_eq hf (he ▸ hi')) x

end Strauss.High.Grid
end
