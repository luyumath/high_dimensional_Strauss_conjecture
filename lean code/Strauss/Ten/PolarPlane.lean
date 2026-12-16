module

public import Strauss.Ten.PolarRay

/-! Planar polar change in the meridian half-plane and cancellation of the radial integral. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Set Metric PDE.Analysis
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {F : ℝ → ℝ} {C : ℝ}

def diskDensity (v : Space 10) (F : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2^8 * (surface 9).real univ *
    (if √(p.1^2+p.2^2) ≤ 1 then F (‖v‖ * p.1 / √(p.1^2+p.2^2)) else 0)

theorem diskDensity_integrable (v : Space 10) (hf : Measurable F) (hb : ∀ z, |F z| ≤ C) :
    Integrable (diskDensity v F) volume := by
  have hC := (abs_nonneg _).trans (hb 0)
  have hm : Measurable (diskDensity v F) := by
    unfold diskDensity
    apply Measurable.mul (by fun_prop)
    apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const) _ measurable_const
    exact hf.comp (by fun_prop : Measurable (fun p : ℝ × ℝ ↦ ‖v‖ * p.1 / √(p.1^2+p.2^2)))
  have hj : Integrable ((closedBall (0:ℝ × ℝ) 1).indicator
      (fun _ ↦ (surface 9).real univ * C)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  refine hj.mono' hm.aestronglyMeasurable ?_
  filter_upwards with p
  by_cases h : √(p.1^2+p.2^2) ≤ 1
  · have he := (Real.sqrt_le_iff.mp h).2
    have ha : |p.1| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp (by nlinarith [sq_nonneg p.2])
    have hb' : |p.2| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp (by nlinarith [sq_nonneg p.1])
    have hp : p ∈ closedBall (0:ℝ × ℝ) 1 := by
      rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
      exact max_le ha hb'
    rw [indicator_of_mem hp,diskDensity,ite_eq_left h,Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,
      abs_of_nonneg measureReal_nonneg]
    calc
      _ ≤ 1 * (surface 9).real univ * C :=
        mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) hb')
          measureReal_nonneg) (hb _) (abs_nonneg _) (by positivity)
      _ = _ := by rw [one_mul]
  · rw [diskDensity,ite_eq_right h,mul_zero,norm_zero]
    exact indicator_nonneg (fun _ _ ↦ mul_nonneg measureReal_nonneg hC) _

theorem rayBall_disk (v : Space 10) (hf : Measurable F) (hb : ∀ z, |F z| ≤ C) :
    (∫ y, rayBall v F y) = ∫ p in {p : ℝ × ℝ | 0 < p.2}, diskDensity v F p := by
  rw [rayBall_cylinder v hf hb,show {p : ℝ × ℝ | 0 < p.2} = univ ×ˢ Ioi (0:ℝ) by ext; simp,
    Measure.volume_eq_prod, setIntegral_prod _ (diskDensity_integrable v hf hb).integrableOn,
    setIntegral_univ]
  rfl

theorem disk_polar_apply (v : Space 10) (F : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    r * diskDensity v F (r * Real.cos θ,r * Real.sin θ) =
      (Iic (1 : ℝ)).indicator (fun x ↦ x^9) r *
        ((surface 9).real univ * Real.sin θ ^ 8 * F (‖v‖ * Real.cos θ)) := by
  have he : √((r * Real.cos θ)^2+(r * Real.sin θ)^2) = r := by
    rw [mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one,Real.sqrt_sq hr.le]
  have hq : ‖v‖ * (r * Real.cos θ) / r = ‖v‖ * Real.cos θ := by field_simp
  simp only [diskDensity,he,hq,indicator,mem_Iic]
  split <;> ring


theorem rayBall_plane (v : Space 10) (hf : Measurable F) (hb : ∀ z, |F z| ≤ C) :
    (∫ y, rayBall v F y) =
    1/10 * ((surface 9).real univ * ∫ θ in Ioo 0 Real.pi,
      Real.sin θ ^ 8 * F (‖v‖ * Real.cos θ)) := by
  let f := (Iic (1:ℝ)).indicator (fun x ↦ x^9)
  let g := fun θ ↦ (surface 9).real univ * Real.sin θ ^ 8 * F (‖v‖ * Real.cos θ)
  have he : EqOn (fun p : ℝ × ℝ ↦ p.1 * diskDensity v F
        (p.1 * Real.cos p.2, p.1 * Real.sin p.2))
      (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (Ioi 0 ×ˢ Ioo 0 Real.pi) :=
    fun p hp ↦ disk_polar_apply v F hp.1 p.2
  rw [rayBall_disk v hf hb,integral_upperHalfPlane_polar,
    setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) he,
    Measure.volume_eq_prod,setIntegral_prod_mul f g]
  dsimp only [f,g]
  simp_rw [mul_assoc ((surface 9).real univ)]
  rw [setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic,radial_nine,integral_const_mul]

theorem sphere_angle (v : Space 10) (hf : Measurable F) (hb : ∀ z, |F z| ≤ C) :
    (∫ ω : Directions 10, F ⟪v,(ω : Space 10)⟫ ∂surface 10) =
      (surface 9).real univ * ∫ θ in Ioo 0 Real.pi, Real.sin θ ^ 8 * F (‖v‖ * Real.cos θ) :=
  mul_left_cancel₀ (by norm_num : (1:ℝ)/10 ≠ 0)
    ((rayBall_polar v hf hb).symm.trans (rayBall_plane v hf hb))

end Strauss.Ten
