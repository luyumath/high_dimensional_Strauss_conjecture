module

public import Strauss.Ten.PolarJoin
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Unit-ball extension of the angular integrand and its ten-dimensional radial factor. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Set Metric PDE.Analysis
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {F : ℝ → ℝ} {C : ℝ}

def rayBall (v : Space 10) (F : ℝ → ℝ) :=
  (closedBall (0 : Space 10) 1).indicator (fun y ↦ F (⟪v,y⟫ / ‖y‖))

theorem rayBall_integrable (v : Space 10) (hf : Measurable F) (hb : ∀ z, |F z| ≤ C) :
    Integrable (rayBall v F) volume := by
  refine (integrable_indicator_iff measurableSet_closedBall).mpr ?_
  have hm : Measurable (fun y : Space 10 ↦ ⟪v,y⟫ / ‖y‖) := by fun_prop
  exact Measure.integrableOn_of_bounded measure_closedBall_lt_top.ne
    (hf.comp hm).aestronglyMeasurable (M := C)
    (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hb _)

theorem rayBall_smul (v : Space 10) (F : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (ω : Directions 10) :
    rayBall v F (r • (ω : Space 10)) = if r ≤ 1 then F ⟪v,(ω : Space 10)⟫ else 0 := by
  have h : ‖r • (ω : Space 10)‖ = r := by
    rw [norm_smul,mem_sphere_zero_iff_norm.mp ω.property,mul_one,Real.norm_eq_abs,abs_of_pos hr]
  simp only [rayBall,indicator,mem_closedBall,dist_zero_right,h,inner_smul_right,
    mul_div_cancel_left₀ _ hr.ne']

theorem radial_nine : (∫ r in Ioc (0:ℝ) 1, r ^ 9) = 1/10 := by
  rw [← intervalIntegral.integral_of_le zero_le_one,integral_pow]
  norm_num

theorem rayBall_polar (v : Space 10) (hf : Measurable F) (hb : ∀ z, |F z| ≤ C) :
    (∫ y, rayBall v F y) = 1/10 * ∫ ω : Directions 10, F ⟪v,(ω : Space 10)⟫ ∂surface 10 := by
  rw [integral_polar_addHaar_iterated_sphereFirst volume _ (rayBall_integrable v hf hb),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  have he : EqOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ (Space 10) - 1) •
      rayBall v F (r • (ω : Space 10)))
      ((Iic (1:ℝ)).indicator fun r ↦ r^9 * F ⟪v,(ω : Space 10)⟫) (Ioi 0) := by
    intro r hr
    dsimp only
    rw [finrank_euclideanSpace_fin,show 10-1 = (9:ℕ) by decide,smul_eq_mul,rayBall_smul v F hr]
    by_cases h : r ≤ 1 <;> simp [h]
  rw [setIntegral_congr_fun measurableSet_Ioi he,setIntegral_indicator measurableSet_Iic,
    Ioi_inter_Iic,integral_mul_const,radial_nine]

theorem rayBall_cylinder (v : Space 10) (hf : Measurable F) (hb : ∀ z, |F z| ≤ C) :
    (∫ y, rayBall v F y) =
      ∫ t : ℝ, ∫ r in Ioi (0:ℝ), r^8 * (surface 9).real univ *
        (if √(t^2+r^2) ≤ 1 then F (‖v‖ * t / √(t^2+r^2)) else 0) := by
  obtain ⟨e,he⟩ := polar_axis v
  let g := rayBall v F ∘ e.symm
  have hg : Integrable g volume :=
    e.symm.measurePreserving.integrable_comp_of_integrable (rayBall_integrable v hf hb)
  rw [← e.symm.measurePreserving.integral_comp e.symm.toHomeomorph.measurableEmbedding
    (rayBall v F)]
  change (∫ y, g y) = _
  rw [integral_polarJoin hg]
  refine integral_congr_ae (.of_forall fun t ↦ setIntegral_congr_fun measurableSet_Ioi ?_)
  intro r _
  have h (ω : Directions 9) :
      g (polarJoin (t,r • (ω : Space 9))) =
        if √(t^2+r^2) ≤ 1 then F (‖v‖ * t / √(t^2+r^2)) else 0 := by
    simp only [g,Function.comp_apply,rayBall,indicator,mem_closedBall,dist_zero_right,
      e.symm.norm_map,he,e.apply_symm_apply,polarJoin_first,polarJoin_norm]
  simp_rw [h]
  rw [integral_const,smul_eq_mul,mul_assoc]

end Strauss.Ten
