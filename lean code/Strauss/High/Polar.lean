module

public import Strauss.High.Reuse.Radial
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The radial integral in the scale lemma, with a separate proof of integrability. -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace Strauss.High.Grid

variable {n : ℕ} {k : ℝ}

def profile (k r : ℝ) : ℝ := (1 + r^2)^(-k/2)

theorem profile_cont (k : ℝ) : Continuous (profile k) :=
  (continuous_const.add (continuous_id.pow 2)).rpow_const
    (fun r => Or.inl (show (1 : ℝ) + r^2 ≠ 0 by positivity))

theorem profile_le_one (hk : 0 < k) (r : ℝ) : profile k r ≤ 1 :=
  (Real.rpow_le_rpow_of_nonpos zero_lt_one (le_add_of_nonneg_right (sq_nonneg r))
    (show -k/2 ≤ 0 by linarith)).trans_eq (Real.one_rpow _)

theorem profile_tail (hk : 0 < k) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    r^(n-1) * profile k r ≤ r^(((n-1 : ℕ) : ℝ)-k) := by
  have h := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hr)
    (le_add_of_nonneg_left (a := r^2) zero_le_one) (show -k/2 ≤ 0 by linarith)
  have hpow : (r^2)^(-k/2) = r^(-k) := by
    rw [← Real.rpow_natCast_mul hr.le, show (↑(2 : ℕ) : ℝ) * (-k/2) = -k by norm_num; ring]
  rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left (h.trans_eq hpow) (pow_nonneg hr.le _)

theorem integral_near (hn : 0 < n) :
    (∫ r in Ioc (0 : ℝ) 1, r^(n-1)) = 1 / (n : ℝ) := by
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_pow, Nat.sub_add_cancel hn,
    one_pow, zero_pow hn.ne', sub_zero, ← Nat.cast_succ, Nat.succ_eq_add_one,
    Nat.sub_add_cancel hn]

theorem radial_parts (hn : 0 < n) (hk : (n : ℝ) < k) :
    IntegrableOn (fun r => r^(n-1) * profile k r) (Ioi 0) ∧
    (∫ r in Ioi 0, r^(n-1) * profile k r) ≤ 1 / (n : ℝ) + 1 / (k-n) := by
  have hk0 : 0 < k := lt_trans (by exact_mod_cast hn) hk
  have hc := (continuous_id.pow (n-1)).mul (profile_cont k)
  have hu : IntegrableOn (fun r : ℝ => r^(n-1)) (Ioc 0 1) :=
    ((continuous_id.pow (n-1)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hi : IntegrableOn (fun r => r^(n-1) * profile k r) (Ioc 0 1) :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hinner : (∫ r in Ioc 0 1, r^(n-1) * profile k r) ≤ 1 / (n : ℝ) := by
    refine (setIntegral_mono_on hi hu measurableSet_Ioc ?_).trans_eq (integral_near hn)
    intro r hr
    exact mul_le_of_le_one_right (pow_nonneg hr.1.le _) (profile_le_one hk0 r)
  have hdim : ((n-1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  have hex : ((n-1 : ℕ) : ℝ) - k < -1 := by linarith
  have hv := integrableOn_Ioi_rpow_of_lt hex zero_lt_one
  have ht : IntegrableOn (fun r => r^(n-1) * profile k r) (Ioi 1) := by
    refine Integrable.mono' hv hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 0 < r := zero_lt_one.trans hr
    have hpos : 0 ≤ profile k r := Real.rpow_nonneg (show 0 ≤ 1 + r^2 by positivity) _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hr'.le (n-1)) hpos)]
    exact profile_tail hk0 hr' n
  have houter : (∫ r in Ioi 1, r^(n-1) * profile k r) ≤ 1 / (k-n) := by
    refine (setIntegral_mono_on ht hv measurableSet_Ioi
      (fun _ hr => profile_tail hk0 (zero_lt_one.trans hr) n)).trans_eq ?_
    rw [integral_Ioi_rpow_of_lt hex zero_lt_one, Real.one_rpow,
      show ((n-1 : ℕ) : ℝ) - k + 1 = -(k-n) by linarith, neg_div_neg_eq]
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi hi ht]
  exact ⟨hi.union ht, add_le_add hinner houter⟩

theorem profile_integral (hn : 0 < n) (hk : (n : ℝ) < k) :
    Integrable (fun x : Space n => profile k ‖x‖) ∧
    (∫ x : Space n, profile k ‖x‖) ≤ Reuse.unitSphereArea n * (1 / (n : ℝ) + 1 / (k-n)) := by
  let : Fact (0 < n) := ⟨hn⟩
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨hi,hb⟩ := radial_parts hn hk
  constructor
  · apply (integrable_fun_norm_addHaar volume (f := profile k)).mpr
    simpa only [Space, finrank_euclideanSpace_fin,smul_eq_mul] using hi
  · rw [Reuse.integral_radial n (profile k)]
    exact mul_le_mul_of_nonneg_left hb (show 0 ≤ Reuse.unitSphereArea n from
      ENNReal.toReal_nonneg)

end Strauss.High.Grid
end
