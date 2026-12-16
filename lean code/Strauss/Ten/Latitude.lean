module

public import Strauss.Ten.PolarPlane
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The ten-dimensional latitude weight, with the surface area factor left unnormalized. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Set

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


def latitude (z : ℝ) := (1-z^2) ^ ((7:ℝ)/2)

theorem continuous_latitude : Continuous latitude :=
  (continuous_const.sub (continuous_id'.pow 2)).rpow_const (fun _ ↦ Or.inr (by norm_num))

theorem latitude_cos {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    latitude (Real.cos θ) = Real.sin θ ^ 7 := by
  have hs : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  rw [latitude,hs,← Real.rpow_natCast_mul (Real.sin_nonneg_of_mem_Icc hθ),
    show ((2:ℕ):ℝ) * (7/2) = ((7:ℕ):ℝ) by norm_num,Real.rpow_natCast]

theorem integral_cos_latitude {F : ℝ → ℝ} (hf : Continuous F) :
    (∫ θ in Ioo 0 Real.pi, Real.sin θ ^ 8 * F (Real.cos θ)) =
      ∫ z in (-1:ℝ)..1, F z * latitude z := by
  let g := fun z ↦ F z * latitude z
  have he := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := Real.pi)
    (f := Real.cos) (f' := fun θ ↦ - Real.sin θ) (g := g)
    (fun θ _ ↦ Real.hasDerivAt_cos θ) Real.continuous_sin.neg.continuousOn
    (hf.mul continuous_latitude)
  rw [Real.cos_zero,Real.cos_pi,intervalIntegral.integral_symm (-1) 1] at he
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le Real.pi_pos.le]
  apply neg_injective
  change -_ = -(∫ z in (-1:ℝ)..1, g z)
  rw [← he,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro θ hθ
  rw [uIcc_of_le Real.pi_pos.le] at hθ
  dsimp only [Function.comp_apply,g]
  rw [latitude_cos hθ]
  ring

theorem sphere_latitude (v : Space 10) {F : ℝ → ℝ} {C : ℝ} (hf : Continuous F)
    (hb : ∀ z, |F z| ≤ C) :
    (∫ ω : Directions 10, F ⟪v,(ω : Space 10)⟫ ∂surface 10) =
      (surface 9).real univ * ∫ z in (-1:ℝ)..1, F (‖v‖ * z) * latitude z := by
  rw [sphere_angle v hf.measurable hb]
  exact congrArg ((surface 9).real univ * ·) (integral_cos_latitude
    (F := fun z ↦ F (‖v‖ * z)) (hf.comp (continuous_const.mul continuous_id')))

end Strauss.Ten
