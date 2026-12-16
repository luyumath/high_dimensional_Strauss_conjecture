module

public import Strauss.High.DyadicInversion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The one-dimensional kernel of the spherical integral and its integrable tail. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {μ k P Y N r t R v D A C : ℝ}

def capKernel (μ k P Y v : ℝ) := (P+Y*v)^(-k)*v^(μ-1)

theorem capKernel_nonneg (hP : 0 < P) (hY : 0 ≤ Y) (hv : 0 ≤ v) :
    0 ≤ capKernel μ k P Y v := by
  unfold capKernel
  positivity

theorem capKernel_continuous (hμ : 1 ≤ μ) (hP : 0 < P) (hY : 0 ≤ Y) :
    ContinuousOn (capKernel μ k P Y) (Ici 0) := by
  have hf : Continuous (fun v : ℝ => P+Y*v) :=
    continuous_const.add (continuous_const.mul continuous_id)
  refine (hf.continuousOn.rpow_const ?_).mul
    (Real.continuous_rpow_const (sub_nonneg.mpr hμ)).continuousOn
  intro v hv
  exact Or.inl (add_pos_of_pos_of_nonneg hP (mul_nonneg hY hv)).ne'

theorem capKernel_integrable (hμ : 1 ≤ μ) (hP : 0 < P) (hY : 0 ≤ Y) :
    IntegrableOn (capKernel μ k P Y) (Ioc 0 2) :=
  ((capKernel_continuous hμ hP hY).mono (show Icc (0:ℝ) 2 ⊆ Ici 0 from Icc_subset_Ici_self)).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

theorem capKernel_tail_le (hμ : 1 ≤ μ) (hv : 0 ≤ v) :
    capKernel μ k 1 1 v ≤ (v+1)^(μ-1-k) := by
  rw [capKernel, one_mul, add_comm (1:ℝ), sub_eq_add_neg (μ-1), Real.rpow_add (by positivity),
    mul_comm]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hv (by linarith) (by linarith)) (by positivity)

theorem capKernel_tail (hμ : 1 ≤ μ) (hk : μ < k) :
    IntegrableOn (capKernel μ k 1 1) (Ioi 0) := by
  have hi := integrableOn_add_rpow_Ioi_of_lt (by linarith : μ-1-k < -1)
    (by norm_num : -(1:ℝ) < 0)
  have hc : ContinuousOn (capKernel μ k 1 1) (Ioi 0) :=
    (capKernel_continuous hμ (by norm_num) (by norm_num)).mono Ioi_subset_Ici_self
  refine Integrable.mono' hi (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  rw [Real.norm_of_nonneg (capKernel_nonneg zero_lt_one zero_le_one (le_of_lt hv))]
  exact capKernel_tail_le hμ (le_of_lt hv)

theorem capKernel_mass_nonneg (μ k : ℝ) :
    0 ≤ ∫ z in Ioi (0:ℝ), capKernel μ k 1 1 z :=
  setIntegral_nonneg measurableSet_Ioi (fun _ hz => capKernel_nonneg zero_lt_one zero_le_one
    (le_of_lt hz))

end Strauss.High.Grid
end
