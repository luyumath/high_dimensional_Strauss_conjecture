module

public import Strauss.Ten.LpEmbed
public import Strauss.Ten.Vendor.FunctionSpaces.Analysis.Lp.Inclusion

/-! Finite support in the local norms of §5.1. The fourth difference costs four units of length. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

variable {a H h : ℝ} {r : ℝ≥0∞} {w : ℝ → ℂ}

theorem fourth_congr_steps {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x v : V} {f g : V → ℂ} (he : ∀ j : ℕ, j ≤ 4 → f (x + (j:ℝ) • v) = g (x + (j:ℝ) • v)) :
    Rd.higherDiff 4 v f x = Rd.higherDiff 4 v g x := by
  rw [Rd.higherDiff_def, Rd.higherDiff_def, Rd.higherDiff_apply, Rd.higherDiff_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [he j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

theorem fourth_step_bounds (hh : h ∈ Ioo (0:ℝ) 1) {j : ℕ} (hj : j ≤ 4) :
    0 ≤ (j:ℝ) * h ∧ (j:ℝ) * h ≤ 4 := by
  have hj' : (j:ℝ) ≤ 4 := by exact_mod_cast hj
  exact ⟨mul_nonneg (Nat.cast_nonneg _) hh.1.le,
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hh.2.le).trans hj'⟩

theorem fourth_support (hw : Function.support w ⊆ Icc a (a+H)) (hh : h ∈ Ioo (0:ℝ) 1) :
    Function.support (Rd.higherDiff 4 h w) ⊆ Icc (a-4) (a+H) := by
  intro x hx
  by_contra he
  apply (Function.mem_support.mp hx)
  rw [Rd.higherDiff_def, Rd.higherDiff_apply]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hb := fourth_step_bounds hh (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hz : w (x + (j:ℝ) • h) = 0 := by
    apply Function.notMem_support.mp
    intro hs
    obtain ⟨hl,hu⟩ := hw hs
    rw [smul_eq_mul] at hl hu
    exact he ⟨by linarith [hb.2], by linarith [hb.1]⟩
  rw [hz, mul_zero]

def intervalFactor (H : ℝ) (r : ℝ≥0∞) :=
  ENNReal.ofReal (H+4) ^ (1 / (2:ℝ≥0∞).toReal - 1 / r.toReal)

theorem intervalFactor_ne_top (H : ℝ) (hr : 2 ≤ r) : intervalFactor H r ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg (ENNReal.one_div_toReal_sub_one_div_toReal_nonneg
    two_ne_zero hr) ENNReal.ofReal_ne_top

theorem eLpNorm_two_interval (hr : 2 ≤ r) (hm : AEStronglyMeasurable w volume)
    (hw : Function.support w ⊆ Icc (a-4) (a+H)) :
    eLpNorm w 2 volume ≤ intervalFactor H r * eLpNorm w r volume := by
  have ho := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hr
    (hm.restrict (s := Icc (a-4) (a+H)))
  rw [eLpNorm_restrict_eq_of_support_subset hm hw,
    eLpNorm_restrict_eq_of_support_subset hm hw, Measure.restrict_apply_univ,
    Real.volume_Icc, show a+H-(a-4) = H+4 by ring, mul_comm] at ho
  exact ho

theorem local_base_two (hr : 2 ≤ r) (hm : AEStronglyMeasurable w volume)
    (hw : Function.support w ⊆ Icc a (a+H)) :
    eLpNorm w 2 volume ≤ intervalFactor H r * eLpNorm w r volume :=
  eLpNorm_two_interval (a := a) hr hm (hw.trans (Icc_subset_Icc_left (by linarith)))

theorem local_difference_two (hr : 2 ≤ r) (hm : AEStronglyMeasurable w volume)
    (hw : Function.support w ⊆ Icc a (a+H)) (σ : ℝ) :
    lineDifferenceSq σ 2 w ≤ intervalFactor H r ^ 2 * lineDifferenceSq σ r w := by
  unfold lineDifferenceSq
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (intervalFactor_ne_top H hr))]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
  have he := eLpNorm_two_interval hr (w := Rd.higherDiff 4 t w)
    (Rd.aestronglyMeasurable_higherDiff hm 4 t) (fourth_support hw ht)
  rw [← mul_assoc, ← mul_pow]
  exact mul_le_mul_left (pow_le_pow_left₀ bot_le he 2) _

end Strauss.Ten
