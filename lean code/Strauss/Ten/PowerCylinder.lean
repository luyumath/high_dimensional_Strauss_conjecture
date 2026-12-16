module

public import Strauss.Ten.SpatialCylinder

/-! The L¹ time bound on the nonlinear source gives the cylinder estimate of §1.5. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set Metric

namespace Strauss.Ten
open Strauss.Free

variable {p : ℝ} {u : ℝ × Space 10 → ℝ} {U F : ℝ → L2 10}

theorem RealSections.power_ae (hu : RealSections u U) (hF : PowerOf p U F forwardTime) :
    ∀ᵐ t ∂forwardTime, ∀ᵐ x ∂volume, F t x = (absPower p (u (t,x)) : ℂ) := by
  have ht : ∀ᵐ t ∂forwardTime, 0 ≤ t := ae_restrict_mem measurableSet_Ici
  filter_upwards [hF,ht] with t he ht'
  filter_upwards [he,hu.2 t ht'] with x hx hy
  exact hx.trans ((congrArg (powerValue p) hy.symm).trans (powerValue_real _ _))

theorem power_enorm (hp : 0 ≤ p) (y : ℝ) :
    ‖(absPower p y : ℂ)‖ₑ = ‖y‖ₑ ^ p := by
  rw [← ofReal_norm,← ofReal_norm,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    absPower,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp]

def cylinderMass (p : ℝ) (u : ℝ × Space 10 → ℝ) (T R : ℝ) : ℝ≥0∞ :=
  ∫⁻ t, ∫⁻ x in closedBall (0 : Space 10) R, ‖u (t,x)‖ₑ ^ p ∂volume ∂closedTime 0 T

theorem cylinder_bound (hp : 0 ≤ p) (hu : RealSections u U) (hF : PowerOf p U F forwardTime)
    (hi : Integrable F forwardTime) (T R : ℝ) :
    cylinderMass p u T R ≤ volume (closedBall (0 : Space 10) R) ^ (1/2:ℝ) *
        eLpNorm F 1 (closedTime 0 T) ∧
      volume (closedBall (0 : Space 10) R) ^ (1/2:ℝ) * eLpNorm F 1 (closedTime 0 T) < ⊤ := by
  have ht := closedTime_forward (b := T) le_rfl
  have hc := hi.mono_measure ht
  have hb : volume (closedBall (0 : Space 10) R) ^ (1/2:ℝ) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne
  refine ⟨?_,ENNReal.mul_lt_top hb (memLp_one_iff_integrable.mpr hc).eLpNorm_lt_top⟩
  rw [eLpNorm_one_eq_lintegral_eNorm hc.aestronglyMeasurable,← lintegral_const_mul' _ _ hb.ne]
  apply lintegral_mono_ae
  filter_upwards [(ae_mono ht) (hu.power_ae hF)] with t he
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (spatial_cylinder (F t) R)
  filter_upwards [ae_restrict_of_ae he] with x hx
  exact (power_enorm hp _).symm.trans (congrArg (fun z ↦ ‖z‖ₑ) hx.symm)

end Strauss.Ten
