module

public import Strauss.Ten.StripData

/-! The exact affine powers and both normalization identities in 5.A8 (3). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter TauCeti.StripSimple
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free



def stripD (z : ℂ) : ℂ := (1 - z) / 2 + z / 4

def bandTheta (r : ℝ) : ℝ := 2 - 4 / r

theorem bandTheta_mem {r : ℝ} (hr : 2 < r) (hr' : r < 4) :
    bandTheta r ∈ Set.Ioo (0 : ℝ) 1 := by
  have h : 0 < r := by linarith
  unfold bandTheta
  exact ⟨sub_pos.mpr ((div_lt_iff₀ h).mpr (by linarith)),
    by linarith [(lt_div_iff₀ h).mpr (by linarith : 1 * r < 4)]⟩

theorem bandTheta_interpolate (r : ℝ) :
    r⁻¹ = (1 - bandTheta r) / 2 + bandTheta r / 4 := by
  unfold bandTheta
  ring

theorem stripD_re (z : ℂ) : (stripD z).re = (1 - z.re) / 2 + z.re / 4 := by
  rw [stripD,Complex.add_re,show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,Complex.div_ofReal_re,Complex.div_ofReal_re,
    Complex.sub_re,Complex.one_re]

theorem expo_band_input {r : ℝ} (hr : 0 < r) (z : ℂ) :
    expo (bandTheta r) (-r / 4) z = r * stripD z := by
  have h : (r : ℂ) * (bandTheta r : ℂ) = 2 * r - 4 := by
    exact_mod_cast (show r * bandTheta r = 2 * r - 4 by unfold bandTheta; field_simp)
  rw [expo,stripD]
  push_cast
  linear_combination h / 4

theorem expo_band_dual {r q : ℝ} (hr : 0 < r) (hq : r.HolderConjugate q) (z : ℂ) :
    expo (bandTheta r) (q / 4) z = q * (1 - stripD z) := by
  have he : q * bandTheta r = 4 - 2 * q := by
    unfold bandTheta
    field_simp
    linarith [hq.mul_eq_add]
  have h : (q : ℂ) * (bandTheta r : ℂ) = 4 - 2 * q := by exact_mod_cast he
  rw [expo,stripD]
  push_cast
  linear_combination - h / 4

variable {r q t b : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)] [Fact (1 ≤ t)] [Fact (1 ≤ b)]

theorem stripPower_line (hr : r ≠ ⊤) (ht : t ≠ ⊤) {w : ℂ}
    (hw : w.re = r.toReal * t.toReal⁻¹) {u : BandSimple} (hu : ‖simpleLp hr u‖ = 1) :
    ‖simpleLp ht (stripPower w u)‖ = 1 := by
  have hp := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr
  have ht' := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ t)).ne' ht
  have hw' : 0 < w.re := by rw [hw]; positivity
  refine stripPower_unit hr ht hw' ?_ hu
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top ht ENNReal.ofReal_ne_top) hr).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hw'.le,hw]
  field_simp

theorem stripPower_lines [r.HolderConjugate q] [t.HolderConjugate b] (hr : r ≠ ⊤)
    (hq : q ≠ ⊤) (ht : t ≠ ⊤) (hb : b ≠ ⊤) {z : ℂ} (hz : (stripD z).re = t.toReal⁻¹)
    {u v : BandSimple} (hu : ‖simpleLp hr u‖ = 1) (hv : ‖simpleLp hq v‖ = 1) :
    ‖simpleLp ht (stripPower (expo (bandTheta r.toReal) (-r.toReal / 4) z) u)‖ = 1 ∧
    ‖simpleLp hb (stripPower (expo (bandTheta r.toReal) (q.toReal / 4) z) v)‖ = 1 := by
  have hp := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr
  have he := (ENNReal.HolderConjugate.toReal_of_ne_top ht hb).inv_add_inv_eq_one
  constructor
  · refine stripPower_line hr ht ?_ hu
    rw [expo_band_input hp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,hz,zero_mul,sub_zero]
  · refine stripPower_line hq hb ?_ hv
    rw [expo_band_dual hp (ENNReal.HolderConjugate.toReal_of_ne_top hr hq),Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re,Complex.one_re,hz,
      show 1 - t.toReal⁻¹ = b.toReal⁻¹ by linarith]

end Strauss.Ten
