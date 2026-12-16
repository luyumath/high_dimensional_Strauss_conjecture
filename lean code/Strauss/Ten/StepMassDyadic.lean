module

public import Strauss.Ten.StepCompare
public import Strauss.Ten.Vendor.TauCeti.MeasureTheory.Measure.Haar.MultHaar

/-! The measure dh/h on each dyadic step interval and integration of the squared bound. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

theorem stepShell_cover : Ioc (0:ℝ) 1 ⊆ ⋃ j, stepShell j := by
  intro h hh
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ((one_le_div hh.1).2 hh.2) one_lt_two
  rw [le_div_iff₀ hh.1] at hj
  rw [div_lt_iff₀ hh.1] at hj'
  refine mem_iUnion.mpr ⟨j,?_,?_⟩
  · rw [← one_div, div_lt_iff₀ (by positivity), mul_comm]
    exact hj'
  rw [← one_div, le_div_iff₀ (by positivity), mul_comm]
  exact hj

theorem stepShell_mass (j : ℕ) :
    ∫⁻ h in stepShell j, ENNReal.ofReal h⁻¹ = ENNReal.ofReal (Real.log 2) := by
  have h0 : (0 : ℝ) < (2 ^ (j+1))⁻¹ := by positivity
  have he : ((2:ℝ)^(j+1))⁻¹ ≤ (2^j)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  have hs : Ico (((2:ℝ)^(j+1))⁻¹) ((2^j)⁻¹) ⊆ Ioi 0 := fun _ hh ↦ h0.trans_le hh.1
  have hm := TauCeti.multHaar_Ico h0 he
  rw [TauCeti.multHaar_def, withDensity_apply _ measurableSet_Ico,
    Measure.restrict_restrict measurableSet_Ico, inter_eq_self_of_subset_left hs,
    restrict_Ico_eq_restrict_Ioc, Real.log_inv, Real.log_inv, Real.log_pow, Real.log_pow] at hm
  refine hm.trans (congrArg ENNReal.ofReal ?_)
  push_cast
  ring

theorem weight_fourth_split {h : ℝ} (hp : 0 < h) (σ : ℝ) (a : ℝ≥0∞) :
    a ^ 2 * ENNReal.ofReal (h ^ (-1 - 2 * σ)) =
      (ENNReal.ofReal (h ^ (-σ)) * a) ^ 2 * ENNReal.ofReal h⁻¹ := by
  have he : h ^ (-1 - 2 * σ) = (h ^ (-σ)) ^ (2 : ℕ) * h⁻¹ := by
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_neg_one, ← Real.rpow_add hp]
    congr 1
    push_cast
    ring
  rw [he, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (Real.rpow_nonneg hp.le _),
    mul_pow]
  ring

theorem integrate_stepShell (σ : ℝ) (D : ℝ → ℝ≥0∞) (B : ℕ → ℝ≥0∞)
    (h : ∀ j, ∀ t ∈ stepShell j, ENNReal.ofReal (t ^ (-σ)) * D t ≤ B j) :
    ∫⁻ t in Ioo (0:ℝ) 1, D t ^ 2 * ENNReal.ofReal (t ^ (-1 - 2 * σ)) ≤
      (∑' j, B j ^ 2) * ENNReal.ofReal (Real.log 2) := by
  refine (lintegral_mono_set (Ioo_subset_Ioc_self.trans stepShell_cover)).trans
    ((lintegral_iUnion_le _ _).trans ?_)
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun j ↦ ?_
  calc
    _ ≤ ∫⁻ t in stepShell j, B j ^ 2 * ENNReal.ofReal t⁻¹ := by
      refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
      rw [weight_fourth_split (stepShell_pos ht)]
      exact mul_le_mul_left (pow_le_pow_left₀ bot_le (h j t ht) _) _
    _ = _ := by
      rw [lintegral_const_mul _ (show Measurable (fun t : ℝ ↦ ENNReal.ofReal t⁻¹) from
        measurable_id.inv.ennreal_ofReal), stepShell_mass]

end Strauss.Ten
