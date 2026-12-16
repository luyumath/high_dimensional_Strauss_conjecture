module

public import Strauss.Ten.Chord
public import Strauss.Ten.Vendor.TauCeti.Analysis.SpecialFunctions.Exp.ImaginaryTaylor

/-! Lemma 5.A4. Imaginary-axis Taylor error, including negative and zero frequencies. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


def taylorPhase (m : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (t * Complex.I) - ∑ j ∈ Finset.range (m + 1),
    ((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)

theorem taylorPhase_zero (m : ℕ) : taylorPhase m 0 = 0 := by
  simp [taylorPhase, Finset.sum_range_succ']

theorem taylorPhase_neg (m : ℕ) (t : ℝ) :
    taylorPhase m (-t) = (starRingEnd ℂ) (taylorPhase m t) := by
  unfold taylorPhase
  have h : (starRingEnd ℂ) ((t : ℂ) * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I := by simp
  simp only [map_sub, map_sum, map_div₀, map_pow, map_natCast, ← Complex.exp_conj, h]

theorem norm_taylorPhase_abs (m : ℕ) (t : ℝ) :
    ‖taylorPhase m |t|‖ = ‖taylorPhase m t‖ := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, taylorPhase_neg, Complex.norm_conj]

theorem continuous_taylorPhase (m : ℕ) : Continuous (taylorPhase m) := by
  unfold taylorPhase
  exact (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (t * Complex.I)).sub
    (continuous_finsetSum _ fun j _ ↦ (by fun_prop :
      Continuous fun t : ℝ ↦ ((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)))

theorem pow_div_factorial_le (m : ℕ) (t : ℝ) :
    |t| ^ m / (m.factorial : ℝ) ≤ |t| ^ m := by
  apply div_le_self (by positivity)
  exact_mod_cast (show 1 ≤ m.factorial from Nat.factorial_pos m)

theorem taylorPhase_small (m : ℕ) (t : ℝ) : ‖taylorPhase m t‖ ≤ |t| ^ (m + 1) :=
  (TauCeti.norm_exp_ofReal_mul_I_sub_sum_le (m + 1) t).trans (pow_div_factorial_le _ _)

theorem taylorPhase_large (m : ℕ) (t : ℝ) : ‖taylorPhase m t‖ ≤ 2 * |t| ^ m := by
  unfold taylorPhase
  rw [Finset.sum_range_succ, ← sub_sub, two_mul]
  refine (norm_sub_le _ _).trans (add_le_add
    ((TauCeti.norm_exp_ofReal_mul_I_sub_sum_le m t).trans (pow_div_factorial_le m t)) ?_)
  rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
    mul_one, Complex.norm_natCast]
  exact pow_div_factorial_le _ _

def phaseRemainder (s : ℝ) (m : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖taylorPhase m r‖ ^ 2) * ENNReal.ofReal (r ^ (-1 - 2*s))

def phaseRemainderIntegral (s : ℝ) (m : ℕ) : ℝ≥0∞ :=
  ∫⁻ r in Ioi (0 : ℝ), phaseRemainder s m r

theorem phaseRemainder_le (s : ℝ) (m k : ℕ) {c r : ℝ} (hr : 0 < r)
    (h : ‖taylorPhase m r‖ ≤ c * |r| ^ k) :
    phaseRemainder s m r ≤ ENNReal.ofReal (c ^ 2) *
      ENNReal.ofReal (r ^ (2 * (k : ℝ) - 1 - 2*s)) := by
  rw [abs_of_pos hr] at h
  refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (norm_nonneg _) h 2)) (ENNReal.ofReal (r ^ (-1 - 2*s)))).trans ?_
  rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _),
    ← pow_mul, ← Real.rpow_natCast r (k * 2), ← Real.rpow_add hr,
    show ((k * 2 : ℕ) : ℝ) + (-1 - 2*s) = 2 * (k : ℝ) - 1 - 2*s by push_cast; ring]

theorem phaseRemainder_low {s : ℝ} {m : ℕ} (hs : s < (m : ℝ) + 1) :
    ∫⁻ r in Ioo (0 : ℝ) 1, phaseRemainder s m r < ⊤ := by
  have hint : -1 < 2 * ((m+1 : ℕ) : ℝ) - 1 - 2 * s := by push_cast; linarith
  refine (setLIntegral_mono' measurableSet_Ioo (fun r hr ↦
    phaseRemainder_le s m (m+1) (c := 1) hr.1 (by simpa only [one_mul] using taylorPhase_small m r))).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    TauCeti.lintegral_ofReal_rpow_Ioo hint zero_le_one]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem phaseRemainder_high {s : ℝ} {m : ℕ} (hs : (m : ℝ) < s) :
    ∫⁻ r in Ioi (1 : ℝ), phaseRemainder s m r < ⊤ := by
  have hint : 2 * (m : ℝ) - 1 - 2 * s < -1 := by linarith
  refine (setLIntegral_mono' measurableSet_Ioi (fun r hr ↦
    phaseRemainder_le s m m (zero_lt_one.trans hr) (taylorPhase_large m r))).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    TauCeti.lintegral_ofReal_rpow_Ioi_of_lt hint one_pos]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem phaseRemainderIntegral_lt_top {s : ℝ} {m : ℕ} (hm : (m : ℝ) < s)
    (hs : s < (m : ℝ) + 1) : phaseRemainderIntegral s m < ⊤ := by
  rw [phaseRemainderIntegral, ← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  refine (lintegral_union_le _ _ _).trans_lt ?_
  rw [← restrict_Ioo_eq_restrict_Ioc]
  exact ENNReal.add_lt_top.mpr ⟨phaseRemainder_low hs, phaseRemainder_high hm⟩


/-- Scaling includes the degenerate case ρ = 0, where the error vanishes identically. -/
theorem phaseRemainder_scale {s : ℝ} (hs : 0 < s) (m : ℕ) (ρ : ℝ) :
    (∫⁻ h in Ioi (0 : ℝ), ENNReal.ofReal (‖taylorPhase m (h * ρ)‖ ^ 2) *
      ENNReal.ofReal (h ^ (-1 - 2 * s))) =
      ENNReal.ofReal (|ρ| ^ (2 * s)) * phaseRemainderIntegral s m := by
  rcases eq_or_ne ρ 0 with rfl | hρ
  · simp [taylorPhase_zero, Real.zero_rpow (by positivity : 2 * s ≠ 0)]
  have hc := abs_pos.mpr hρ
  have he := TauCeti.setLIntegral_comp_mul_left_mul_rpow
    (fun t ↦ ENNReal.ofReal (‖taylorPhase m t‖ ^ 2)) hc
    (T := Ioi (0 : ℝ)) (S := Ioi 0) measurableSet_Ioi
    (fun t ↦ by simp only [mem_Ioi, mul_pos_iff_of_pos_left hc])
    (fun _ ht ↦ le_of_lt ht) (-1 - 2 * s)
  rw [show -(-1 - 2 * s + 1) = 2 * s by ring] at he
  refine Eq.trans (lintegral_congr_ae ?_) he
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  rw [← norm_taylorPhase_abs m (t * ρ), abs_mul, abs_of_pos ht, mul_comm t]

end Strauss.Ten
