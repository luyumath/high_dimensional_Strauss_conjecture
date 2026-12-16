module

public import Strauss.Ten.RealSections
public import Strauss.Free.Vendor.FunctionSpaces.Analysis.Lp.IndicatorOperator

/-! Spatial Cauchy–Schwarz on the bounded sections of the cylinders in §1.5. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set Metric

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ}

theorem spatial_cylinder (g : L2 n) (R : ℝ) :
    ∫⁻ x in closedBall (0 : Space n) R, ‖g x‖ₑ ≤
      volume (closedBall (0 : Space n) R) ^ (1/2:ℝ) * ‖g‖ₑ := by
  let S := closedBall (0 : Space n) R
  let μ : Measure (Space n) := volume.restrict S
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hm : MemLp (⇑g) 2 μ := (Lp.memLp g).restrict S
  let g' := hm.toLp (⇑g)
  have he : ‖g'‖ₑ ≤ ‖g‖ₑ := by
    rw [Lp.eNorm_def,Lp.eNorm_def,eLpNorm_congr_ae hm.coeFn_toLp]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have h := Rd.setLIntegral_enorm_le_sqrt_mul_norm_indicatorLp MeasurableSet.univ g'
  rw [Measure.restrict_univ,ENNReal.ofReal_mul (Real.sqrt_nonneg _),ofReal_norm,
    Real.sqrt_eq_rpow,← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by norm_num),
    ofReal_measureReal] at h
  have hc : (∫⁻ x, ‖g x‖ₑ ∂μ) = ∫⁻ x, ‖g' x‖ₑ ∂μ :=
    lintegral_congr_ae (hm.coeFn_toLp.symm.mono fun _ hx ↦ congrArg (fun y ↦ ‖y‖ₑ) hx)
  have hs : μ univ = volume (closedBall (0 : Space n) R) := Measure.restrict_apply_univ S
  rw [hs] at h
  exact hc.trans_le (h.trans (mul_le_mul_right
    ((Rd.enorm_indicatorLp_le MeasurableSet.univ g').trans he) _))

end Strauss.Ten
