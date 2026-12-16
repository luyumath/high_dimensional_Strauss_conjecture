module

public import Strauss.Ten.RegWeight
public import Strauss.Ten.Vendor.PDE.Analysis.MeasureTheory.LpNorm.Convergence

/-! Convergence of the regularized powers in L², including the zero set. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {w : ℝ → ℝ} {p δ : ℝ}

theorem mollifierScale_lt_one (j : ℕ) : mollifierScale j < 1 := by
  rw [mollifierScale, div_lt_iff₀ (by norm_num : (0:ℝ) < 2), div_lt_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) j]

theorem tendsto_regPower (hp : 0 < p) (y : ℝ) :
    Tendsto (fun j ↦ regPower p (mollifierScale j) y) atTop (𝓝 (absPower p y)) := by
  have hB : Tendsto (fun j ↦ regBase (mollifierScale j) y) atTop (𝓝 (|y|^2)) := by
    rw [sq_abs]
    simpa only [regBase, zero_pow (by decide : 2 ≠ 0), add_zero]
      using (tendsto_const_nhds (x := y^2)).add (tendsto_mollifierScale.pow 2)
  have h := (hB.rpow_const (Or.inr (by positivity : 0 ≤ p/2))).sub
    (tendsto_mollifierScale.rpow_const (Or.inr hp.le))
  rw [Real.zero_rpow hp.ne', sub_zero, sq_half_power (abs_nonneg _) p] at h
  exact h

theorem regPower_error_sq (hp : 1 < p) (hδ : 0 < δ) (hd : δ < 1)
    {y : ℝ} (hy : |y| ≤ 1) :
    ‖(regPower p δ y : ℂ) - (absPower p y : ℂ)‖ₑ ^ (2:ℝ≥0∞).toReal ≤
      ENNReal.ofReal ((regBound p + 1)^2) * ENNReal.ofReal (y ^ 2) := by
  have he : |regPower p δ y - absPower p y| ≤ (regBound p + 1) * |y| := by
    rw [add_mul, one_mul]
    refine (abs_sub _ _).trans (add_le_add (regPower_value hδ hd hp hy) ?_)
    rw [abs_of_nonneg (absPower_nonneg _ _)]
    exact absPower_le_self hp.le hy
  rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ofReal_norm, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (abs_nonneg _) he 2).trans_eq ?_)
  rw [mul_pow, sq_abs]

theorem tendsto_regDatum (hp : 1 < p) (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) (ht : eLpNorm w ⊤ volume ≤ 1) :
    Tendsto (fun j ↦ (regDatum p (mollifierScale_pos j) hw hc).toLp 2)
      atTop (𝓝 (linePower (zero_lt_one.trans hp) hw hc)) := by
  let f (j : ℕ) (x : ℝ) := (regPower p (mollifierScale j) (w x) : ℂ) - (absPower p (w x) : ℂ)
  have hp₀ := zero_lt_one.trans hp
  have hf : ∀ j, Continuous (f j) := fun j ↦
    (regDatum p (mollifierScale_pos j) hw hc).continuous.sub
      (Complex.continuous_ofReal.comp ((continuous_absPower hp₀.le).comp hw.continuous))
  have hb : (∫⁻ x, ENNReal.ofReal (w x ^ 2)) ≠ ⊤ :=
    ne_of_lt ((line_sq_le 2 hw hc).trans_lt ENNReal.ofReal_lt_top)
  have hz (x : ℝ) : Tendsto (fun j ↦ f j x) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_regPower hp₀ (w x))).sub_const (absPower p (w x) : ℂ)
    rw [sub_self] at h
    exact h
  have hconv := tendsto_eLpNorm_zero_of_dominated_convergence (μ := volume)
    (l := atTop) (f := f) (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)
    (fun x ↦ ENNReal.ofReal ((regBound p + 1)^2) * ENNReal.ofReal (w x ^ 2))
    (Eventually.of_forall fun j ↦ (hf j).aestronglyMeasurable)
    (Eventually.of_forall fun j ↦ ae_of_all _ fun x ↦
      regPower_error_sq hp (mollifierScale_pos j) (mollifierScale_lt_one j)
        (abs_le_of_top_le hw hc ht x))
    (by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb) (ae_of_all _ hz)
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ _ (absPower_memLp hp₀ hw.continuous hc)).mpr
    (hconv.congr fun j ↦ eLpNorm_congr_ae ?_)
  filter_upwards [(regDatum p (mollifierScale_pos j) hw hc).coeFn_toLp 2] with x hx
  rw [Pi.sub_apply, hx]
  rfl

end Strauss.Ten
