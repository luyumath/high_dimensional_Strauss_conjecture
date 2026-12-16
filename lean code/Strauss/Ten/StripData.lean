module

public import Strauss.Ten.BandDensity
public import Strauss.Ten.Vendor.TauCompat.MeasureTheory.Integral.StripSimple

/-! The finite-support simple functions and their analytic powers used in 5.A8 (3). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter TauCeti.StripSimple
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free



/-- Finite measure support is required only for the initial dense class. -/
abbrev BandSimple := {u : SimpleFunc (Space 10) ℂ // u.FinMeasSupp volume}

variable {r t : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ t)]

theorem simple_mem (hr : r ≠ ⊤) (u : BandSimple) : MemLp u.val r volume :=
  (SimpleFunc.memLp_iff_finMeasSupp (zero_lt_one.trans_le Fact.out).ne' hr).2 u.property

def simpleLp (hr : r ≠ ⊤) (u : BandSimple) : SpatialLp 10 r :=
  (simple_mem hr u).toLp u.val

theorem simpleLp_ae (hr : r ≠ ⊤) (u : BandSimple) : simpleLp hr u =ᵐ[volume] u.val :=
  (simple_mem hr u).coeFn_toLp

theorem simpleLp_norm (hr : r ≠ ⊤) (u : BandSimple) :
    ‖simpleLp hr u‖ = (eLpNorm u.val r volume).toReal := Lp.norm_toLp _ _

def stripPower (w : ℂ) (u : BandSimple) : BandSimple :=
  ⟨u.val.map (powSign w), u.property.map (powSign_zero_right w)⟩

theorem stripPower_one (u : BandSimple) : stripPower 1 u = u :=
  Subtype.ext (map_powSign_one _)

theorem stripPower_zero (w : ℂ) (u : BandSimple) {x : Space 10} (h : u.val x = 0) :
    (stripPower w u).val x = 0 := by
  change powSign w (u.val x) = _
  rw [h,powSign_zero_right]

theorem powSign_norm_eq {w : ℂ} (hw : 0 < w.re) (c : ℂ) :
    ‖powSign w c‖ = ‖c‖ ^ w.re := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [powSign_zero_right,norm_zero,Real.zero_rpow hw.ne']
  have hp := norm_pos_iff.mpr hc
  rw [powSign,norm_mul,norm_div,Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg hp.le,
    div_self hp.ne',one_mul,Real.rpow_def_of_pos hp]
  simp [mul_comm]

theorem stripPower_eLpNorm {w : ℂ} (hw : 0 < w.re) (u : BandSimple) (p : ℝ≥0∞) :
    eLpNorm (stripPower w u).val p volume =
      eLpNorm u.val (p * ENNReal.ofReal w.re) volume ^ w.re := by
  rw [← eLpNorm_norm_rpow u.val u.val.aestronglyMeasurable hw]
  refine eLpNorm_congr_norm_ae (stripPower w u).val.aestronglyMeasurable
    (u.val.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  change ‖powSign w (u.val x)‖ = ‖‖u.val x‖ ^ w.re‖
  rw [powSign_norm_eq hw,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

theorem stripPower_unit (hr : r ≠ ⊤) (ht : t ≠ ⊤) {w : ℂ} (hw : 0 < w.re)
    (he : t * ENNReal.ofReal w.re = r) {u : BandSimple} (hu : ‖simpleLp hr u‖ = 1) :
    ‖simpleLp ht (stripPower w u)‖ = 1 := by
  rw [simpleLp_norm,stripPower_eLpNorm hw,he,← ENNReal.toReal_rpow,← simpleLp_norm hr,hu,
    Real.one_rpow]

end Strauss.Ten
