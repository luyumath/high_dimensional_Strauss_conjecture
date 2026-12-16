module

public import Strauss.Ten.Latitude

/-! Real projections of the oscillatory sphere integral in the second region of 5.A7. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Set

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


def oscillation (k z : ℝ) := Complex.exp (((k * z : ℝ) : ℂ) * Complex.I)

theorem continuous_oscillation (k : ℝ) : Continuous (oscillation k) := by
  unfold oscillation
  fun_prop

theorem norm_oscillation (k z : ℝ) : ‖oscillation k z‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem sphere_oscillation_integrable (v : Space 10) (r : ℝ) :
    Integrable (fun ω : Directions 10 ↦ oscillation r ⟪v,(ω : Space 10)⟫) (surface 10) := by
  have h : Continuous (fun ω : Directions 10 ↦ oscillation r ⟪v,(ω : Space 10)⟫) :=
    (continuous_oscillation r).comp (continuous_const.inner continuous_subtype_val)
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem latitude_projection (v : Space 10) (r : ℝ) (L : ℂ →L[ℝ] ℝ) :
    L (∫ ω : Directions 10, oscillation r ⟪v,(ω : Space 10)⟫ ∂surface 10) =
    L ((surface 9).real univ • ∫ z in (-1:ℝ)..1,
      latitude z • oscillation r (‖v‖ * z)) := by
  have hb (z : ℝ) : |L (oscillation r z)| ≤ ‖L‖ := by
    simpa only [Real.norm_eq_abs,norm_oscillation,mul_one] using L.le_opNorm (oscillation r z)
  have hc : Continuous (fun z ↦ latitude z • oscillation r (‖v‖ * z)) :=
    continuous_latitude.smul ((continuous_oscillation r).comp (continuous_const.mul continuous_id'))
  have hi : IntegrableOn (fun z ↦ latitude z • oscillation r (‖v‖ * z)) (Ioc (-1:ℝ) 1) volume :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h := sphere_latitude v (F := fun z ↦ L (oscillation r z))
    (L.continuous.comp (continuous_oscillation r)) hb
  rw [← L.integral_comp_comm (sphere_oscillation_integrable v r),map_smul,smul_eq_mul,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),← L.integral_comp_comm hi]
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)] at h
  simpa only [map_smul,smul_eq_mul,mul_comm (latitude _)] using h

theorem sphere_oscillation (v : Space 10) (r : ℝ) :
    (∫ ω : Directions 10, oscillation r ⟪v,(ω : Space 10)⟫ ∂surface 10) =
      ((surface 9).real univ : ℂ) *
        ∫ z in (-1:ℝ)..1, oscillation (r * ‖v‖) z * (latitude z : ℂ) := by
  have h := Complex.ext (latitude_projection v r Complex.reCLM)
    (latitude_projection v r Complex.imCLM)
  have he (z : ℝ) : latitude z • oscillation r (‖v‖ * z) =
      oscillation (r * ‖v‖) z * (latitude z : ℂ) := by
    rw [Complex.real_smul,mul_comm]
    simp only [oscillation,mul_assoc]
  simp_rw [he,Complex.real_smul] at h
  exact h

end Strauss.Ten
