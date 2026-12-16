module

public import Strauss.Ten.Normalized

/-! The homogeneity in Lemma 5.A5(5), with the zero function treated explicitly. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {p s : ℝ} {w : ℝ → ℝ}

theorem eHsSq_real_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (s a : ℝ) (f : FourierL2 V) :
    eHsSq s ((a:ℂ) • f) = ENNReal.ofReal (a^2) * eHsSq s f := by
  rw [eHsSq, fourier_smul, eHsSq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul (a:ℂ) (𝓕 f : FourierL2 V)] with η hη
  rw [hη, Pi.smul_apply, smul_eq_mul, eNorm_mul, mul_pow,
    ← ofReal_norm (a:ℂ), ← ENNReal.ofReal_pow (norm_nonneg _),
    Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_left_comm]

def lineMax (w : ℝ → ℝ) : ℝ := (eLpNorm w ⊤ volume).toReal

theorem lineMax_nonneg (w : ℝ → ℝ) : 0 ≤ lineMax w := ENNReal.toReal_nonneg

theorem lineMax_spec (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    ENNReal.ofReal (lineMax w) = eLpNorm w ⊤ volume :=
  ENNReal.ofReal_toReal ((hc.toSchwartzMap hw).memLp ⊤ volume).eLpNorm_ne_top

theorem abs_le_lineMax (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (x : ℝ) :
    |w x| ≤ lineMax w := by
  have h := schwartz_point_le_top (hc.toSchwartzMap hw) x
  rw [SchwartzMap.norm_toLp, Real.norm_eq_abs] at h
  exact h

def lineUnit (w : ℝ → ℝ) (x : ℝ) : ℝ := (lineMax w)⁻¹ * w x

theorem contDiff_lineUnit (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (lineUnit w) :=
  contDiff_const.mul hw

theorem compact_lineUnit (hc : HasCompactSupport w) : HasCompactSupport (lineUnit w) :=
  hc.comp_left (g := fun t ↦ (lineMax w)⁻¹ * t) (mul_zero _)

theorem lineUnit_bound (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    eLpNorm (lineUnit w) ⊤ volume ≤ 1 := by
  change eLpNorm ((lineMax w)⁻¹ • w) ⊤ volume ≤ 1
  have hn := lineMax_nonneg w
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (inv_nonneg.mpr hn),
    ← lineMax_spec hw hc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hn)]
  rcases hn.eq_or_lt with h | h
  · rw [← h, mul_zero, ENNReal.ofReal_zero]
    exact zero_le_one
  · rw [inv_mul_cancel₀ h.ne', ENNReal.ofReal_one]

theorem lineUnit_recover (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (x : ℝ) :
    lineMax w * lineUnit w x = w x := by
  rcases (lineMax_nonneg w).eq_or_lt with h | h
  · have hz := (abs_nonneg _).antisymm (by exact (abs_le_lineMax hw hc x).trans_eq h.symm)
    rw [← h, zero_mul, abs_eq_zero.mp hz.symm]
  · rw [lineUnit, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]

theorem lineData_rescale (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    (lineData hw hc).toLp 2 = (lineMax w : ℂ) •
      (lineData (contDiff_lineUnit hw) (compact_lineUnit hc)).toLp 2 := by
  apply Lp.ext
  let g := lineData (contDiff_lineUnit hw) (compact_lineUnit hc)
  filter_upwards [(lineData hw hc).coeFn_toLp 2, Lp.coeFn_smul (lineMax w : ℂ) (g.toLp 2),
    g.coeFn_toLp 2] with x hx hy hz
  rw [hx, hy, Pi.smul_apply, hz, smul_eq_mul, lineData_apply]
  exact (congrArg Complex.ofReal (lineUnit_recover hw hc x).symm).trans
    (Complex.ofReal_mul _ _)

theorem linePower_rescale (hp : 0 < p) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    linePower hp hw hc = ((lineMax w ^ p : ℝ) : ℂ) •
      linePower hp (contDiff_lineUnit hw) (compact_lineUnit hc) := by
  apply Lp.ext
  let g := linePower hp (contDiff_lineUnit hw) (compact_lineUnit hc)
  filter_upwards [linePower_ae hp hw hc, Lp.coeFn_smul ((lineMax w ^ p : ℝ) : ℂ) g,
    linePower_ae hp (contDiff_lineUnit hw) (compact_lineUnit hc)] with x hx hy hz
  rw [hx, hy, Pi.smul_apply, hz, smul_eq_mul, ← Complex.ofReal_mul]
  have hn := lineMax_nonneg w
  rw [absPower, ← lineUnit_recover hw hc x, abs_mul, abs_of_nonneg hn,
    Real.mul_rpow hn (abs_nonneg _)]
  rfl


theorem scale_power_eq {a : ℝ} (ha : 0 ≤ a) (hp : 1 < p) :
    a^p = a^(p-1) * a := by
  have h := Real.rpow_add_of_nonneg ha (sub_nonneg.mpr hp.le) zero_le_one
  rwa [sub_add_cancel, Real.rpow_one] at h

theorem scalar_smooth (hs : 2 ≤ s) (hs' : s < 4) (hp : 1 < p) (hsp : s < p+1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w),
      MemHs s (linePower (zero_lt_one.trans hp) hw hc) ∧
      eHsSq s (linePower (zero_lt_one.trans hp) hw hc) ≤
        ENNReal.ofReal (C * (lineMax w ^ (p-1))^2) * eHsSq s ((lineData hw hc).toLp 2) := by
  obtain ⟨C,hC,h⟩ := scalar_normalized hs hs' hp hsp
  refine ⟨C,hC,fun {w} hw hc ↦ ?_⟩
  have hh := (h (contDiff_lineUnit hw) (compact_lineUnit hc) (lineUnit_bound hw hc)).2
  have hn := lineMax_nonneg w
  have hfin := (eHsSq_lt_top_iff s _).mpr (lineNormSq_spec (by linarith : 0 ≤ s) hw hc).1
  suffices hle : eHsSq s (linePower (zero_lt_one.trans hp) hw hc) ≤
      ENNReal.ofReal (C * (lineMax w ^ (p-1))^2) * eHsSq s ((lineData hw hc).toLp 2) from
    ⟨(eHsSq_lt_top_iff s _).mp (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)), hle⟩
  rw [linePower_rescale, eHsSq_real_smul, lineData_rescale, eHsSq_real_smul]
  refine (mul_le_mul' le_rfl hh).trans_eq ?_
  rw [scale_power_eq hn hp, mul_pow, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul hC.le]
  ac_rfl

end Strauss.Ten
