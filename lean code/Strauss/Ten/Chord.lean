module

public import Strauss.Ten.Difference
public import Strauss.Ten.Vendor.TauCompat.Analysis.SpecialFunctions.Pow.Integral

/-! The nonnegative scalar integral in Lemma 5.A2, in angular frequency. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


def chordEnergy (s ρ h : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (chord (h * ρ) ^ 8) * ENNReal.ofReal (h ^ (-1 - 2 * s))

def phaseIntegral (s ρ : ℝ) : ℝ≥0∞ := ∫⁻ h in Ioo (0 : ℝ) 1, chordEnergy s ρ h

theorem chord_eq_sin (x : ℝ) : chord x = 2 * |Real.sin (x / 2)| := by
  rw [chord, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos
    (by norm_num : (0 : ℝ) < 2)]

theorem chord_abs (x : ℝ) : chord |x| = chord x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, chord_eq_sin, neg_div, Real.sin_neg, abs_neg, chord_eq_sin]

theorem chord_le_two (x : ℝ) : chord x ≤ 2 := by
  rw [chord_eq_sin]
  exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by norm_num : 0 ≤ (2 : ℝ))).trans_eq
    (mul_one _)

theorem chord_le_abs (x : ℝ) : chord x ≤ |x| :=
  (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)).trans_eq (Real.norm_eq_abs _)

theorem chord_pos {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) : 0 < chord x := by
  rw [chord_eq_sin]
  exact mul_pos (by norm_num) (abs_pos.mpr
    (Real.sin_pos_of_pos_of_lt_pi (half_pos hx) (by linarith [Real.two_le_pi])).ne')

theorem measurable_chordEnergy (s ρ : ℝ) : Measurable (chordEnergy s ρ) := by
  unfold chordEnergy chord
  fun_prop

def phaseLower (s : ℝ) : ℝ≥0∞ := ∫⁻ h in Ioo ((1 : ℝ)/2) 1, chordEnergy s 1 h

theorem phaseLower_pos (s : ℝ) : 0 < phaseLower s := by
  apply (setLIntegral_pos_iff (measurable_chordEnergy s 1)).mpr
  refine lt_of_lt_of_le (b := volume (Ioo ((1 : ℝ)/2) 1)) ?_ (measure_mono ?_)
  · rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  intro h hh
  refine ⟨?_, hh⟩
  have h0 : 0 < h := lt_trans (by norm_num : (0 : ℝ) < 1/2) hh.1
  change chordEnergy s 1 h ≠ 0
  rw [chordEnergy, mul_one]
  exact mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos (chord_pos h0 hh.2.le) 8)).ne'
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos h0 _)).ne'

theorem phase_scale (s : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    phaseIntegral s ρ = ENNReal.ofReal (|ρ| ^ (2 * s)) *
      ∫⁻ t in Ioo (0 : ℝ) |ρ|, chordEnergy s 1 t := by
  have hc := abs_pos.mpr hρ
  have hchange := TauCeti.setLIntegral_comp_mul_left_mul_rpow
    (fun t ↦ ENNReal.ofReal (chord t ^ 8)) hc
    (T := Ioo (0 : ℝ) 1) (S := Ioo 0 |ρ|) measurableSet_Ioo
    (fun t ↦ by
      simp only [mem_Ioo, mul_pos_iff_of_pos_left hc, mul_lt_iff_lt_one_right hc])
    (fun t ht ↦ ht.1.le) (-1 - 2 * s)
  rw [show -(-1 - 2 * s + 1) = 2 * s by ring] at hchange
  simp only [phaseIntegral, chordEnergy, mul_one]
  refine Eq.trans (lintegral_congr_ae ?_) hchange
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))]
    with t ht
  rw [← chord_abs (t * ρ), abs_mul, abs_of_pos ht.1, mul_comm t]


theorem chordEnergy_small (s ρ : ℝ) {h : ℝ} (hh : 0 < h) :
    chordEnergy s ρ h ≤ ENNReal.ofReal (|ρ| ^ 8) * ENNReal.ofReal (h ^ (7 - 2 * s)) := by
  have hb := chord_le_abs (h * ρ)
  rw [abs_mul, abs_of_pos hh] at hb
  unfold chordEnergy
  refine le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (norm_nonneg _) hb 8)) _) ?_
  rw [mul_pow, mul_comm (h ^ 8), ENNReal.ofReal_mul (by positivity), mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast h 8, ← Real.rpow_add hh,
    show ((8 : ℕ) : ℝ) + (-1 - 2 * s) = 7 - 2 * s by norm_num; ring]

theorem phase_low {s : ℝ} (hs : s < 4) (ρ : ℝ) :
    phaseIntegral s ρ ≤ ENNReal.ofReal (|ρ| ^ 8 / (8 - 2 * s)) := by
  unfold phaseIntegral
  refine (setLIntegral_mono' measurableSet_Ioo (fun h hh ↦ chordEnergy_small s ρ hh.1)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    TauCeti.lintegral_ofReal_rpow_Ioo (by linarith : -1 < 7 - 2 * s) zero_le_one,
    Real.one_rpow, ← ENNReal.ofReal_mul (by positivity), ← mul_div_assoc, mul_one,
    show 7 - 2 * s + 1 = 8 - 2 * s by ring]

theorem chordEnergy_large (s h : ℝ) :
    chordEnergy s 1 h ≤ ENNReal.ofReal ((2 : ℝ) ^ 8) * ENNReal.ofReal (h ^ (-1 - 2 * s)) := by
  unfold chordEnergy
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (norm_nonneg _) (chord_le_two _) 8)) _

theorem phase_tail {s : ℝ} (hs : 0 < s) :
    ∫⁻ h in Ioi (1 : ℝ), chordEnergy s 1 h ≤ ENNReal.ofReal ((2 : ℝ)^8 / (2*s)) := by
  refine (lintegral_mono (fun h ↦ chordEnergy_large s h)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith : -1 - 2 * s < -1) one_pos,
    Real.one_rpow, show -1 - 2 * s + 1 = -(2 * s) by ring, neg_div_neg_eq,
    ← ENNReal.ofReal_mul (by positivity), ← mul_div_assoc, mul_one]

def phaseUpper (s : ℝ) : ℝ := 1 / (8 - 2 * s) + 2^8 / (2 * s)

theorem phase_high {s ρ : ℝ} (hs : 0 < s) (hs' : s < 4) (hρ : 1 < |ρ|) :
    ENNReal.ofReal (|ρ| ^ (2 * s)) * phaseLower s ≤ phaseIntegral s ρ ∧
    phaseIntegral s ρ ≤ ENNReal.ofReal (|ρ| ^ (2 * s)) * ENNReal.ofReal (phaseUpper s) := by
  rw [phase_scale s (abs_pos.mp (zero_lt_one.trans hρ))]
  constructor
  · exact mul_le_mul_right (lintegral_mono_set
      (Ioo_subset_Ioo (by norm_num : (0:ℝ) ≤ 1/2) hρ.le)) _
  apply mul_le_mul_right
  refine (lintegral_mono_set (Ioo_subset_Ioi_self : Ioo (0:ℝ) |ρ| ⊆ Ioi 0)).trans ?_
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  refine (lintegral_union_le _ _ _).trans ?_
  rw [← restrict_Ioo_eq_restrict_Ioc, phaseUpper,
    ENNReal.ofReal_add (by exact div_nonneg zero_le_one (by linarith)) (by positivity)]
  exact add_le_add (by simpa only [phaseIntegral, abs_one, one_pow] using phase_low hs' 1) (phase_tail hs)


theorem phaseLower_lt_top {s : ℝ} (hs' : s < 4) : phaseLower s < ⊤ := by
  have h : phaseLower s ≤ phaseIntegral s 1 :=
    lintegral_mono_set (Ioo_subset_Ioo (by norm_num : (0 : ℝ) ≤ 1/2) le_rfl)
  exact (h.trans (phase_low hs' 1)).trans_lt ENNReal.ofReal_lt_top

theorem phaseUpper_pos {s : ℝ} (hs : 0 < s) (hs' : s < 4) : 0 < phaseUpper s := by
  have hp : 0 < 8 - 2*s := by linarith
  unfold phaseUpper
  positivity

end Strauss.Ten
