module

public import Strauss.Ten.Interpolation
public import Mathlib.Analysis.Complex.RealDeriv

/-! Real compactly supported data and the uniform first estimate of Lemma 5.A3. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {w : ℝ → ℝ} {s q : ℝ} {k : ℕ}

def lineData (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM (hc.toSchwartzMap hw)

theorem lineData_apply (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (x : ℝ) :
    lineData hw hc x = (w x : ℂ) := rfl

theorem abs_le_of_top_le (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (h : eLpNorm w ⊤ volume ≤ 1) (x : ℝ) : |w x| ≤ 1 := by
  have ht := schwartz_point_le_top (hc.toSchwartzMap hw) x
  rw [SchwartzMap.norm_toLp, Real.norm_eq_abs] at ht
  exact ht.trans ((ENNReal.toReal_mono ENNReal.one_ne_top h).trans_eq ENNReal.toReal_one)

theorem lineData_top_le (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (h : eLpNorm w ⊤ volume ≤ 1) : ‖(lineData hw hc).toLp ⊤‖ ≤ 1 := by
  apply (schwartz_top_le_iff _ zero_le_one).mpr
  intro x
  rw [lineData_apply, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le_of_top_le hw hc h x

theorem lineData_iteratedDeriv (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (j : ℕ) :
    iteratedDeriv j (⇑(lineData hw hc)) = fun x ↦ ((iteratedDeriv j w x : ℝ) : ℂ) := by
  induction j with
  | zero => simp only [iteratedDeriv_zero]; rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext x
    exact (hw.differentiable_iteratedDeriv j
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)) x).hasDerivAt.ofReal_comp.deriv

theorem compact_iteratedDeriv (hc : HasCompactSupport w) (j : ℕ) :
    HasCompactSupport (iteratedDeriv j w) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hc
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem integrable_derivPower (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (j : ℕ)
    (hq : 0 < q) : Integrable (fun x ↦ |iteratedDeriv j w x| ^ q) := by
  have hh : Continuous (fun x ↦ |iteratedDeriv j w x| ^ q) :=
    (hw.continuous_iteratedDeriv j (by simp)).abs.rpow_const fun _ ↦ Or.inr hq.le
  exact hh.integrable_of_hasCompactSupport ((compact_iteratedDeriv hc j).abs.comp_left
    (g := fun x : ℝ ↦ x ^ q) (Real.zero_rpow hq.ne'))

theorem integral_derivPower_eq (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (j : ℕ)
    (hq : 0 < q) :
    ∫ x, |iteratedDeriv j w x| ^ q = (derivPower j q (lineData hw hc)).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
    (integrable_derivPower hw hc j hq).aestronglyMeasurable]
  simp only [derivPower, lineData_iteratedDeriv, Complex.norm_real, Real.norm_eq_abs]

/-- Squared Hˢ norm of the real datum in the angular frequency convention. -/
def lineNormSq (s : ℝ) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) : ℝ :=
  (eHsSq s ((lineData hw hc).toLp 2)).toReal

theorem lineNormSq_nonneg (s : ℝ) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    0 ≤ lineNormSq s hw hc := ENNReal.toReal_nonneg

theorem lineNormSq_spec (hs : 0 ≤ s) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    MemHs s ((lineData hw hc).toLp 2) ∧
    ENNReal.ofReal (lineNormSq s hw hc) = eHsSq s ((lineData hw hc).toLp 2) := by
  have hm := memHs_schwartz hs (lineData hw hc)
  exact ⟨hm, ENNReal.ofReal_toReal ((eHsSq_lt_top_iff _ _).mpr hm).ne⟩

theorem real_interpolation_order (hk : 1 ≤ k) (hks : (k : ℝ) ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w),
      eLpNorm w ⊤ volume ≤ 1 →
      ∫ x, |iteratedDeriv k w x| ^ (2 * s / k) ≤ C * lineNormSq s hw hc := by
  have hk' : 0 < (k : ℝ) := by positivity
  have hs := hk'.trans_le hks
  obtain ⟨C, hC, h⟩ := derivPower_le hk hks
  refine ⟨C, hC, fun {w} hw hc htop ↦ ?_⟩
  have hh := h (lineData hw hc) (lineData_top_le hw hc htop)
  rw [← (lineNormSq_spec hs.le hw hc).2, ← ENNReal.ofReal_mul hC.le] at hh
  rw [integral_derivPower_eq hw hc k (by positivity)]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC.le (lineNormSq_nonneg _ _ _)) hh

theorem real_interpolation (hs : 2 ≤ s) (hs' : s < 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w),
      eLpNorm w ⊤ volume ≤ 1 → ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ s →
      ∫ x, |iteratedDeriv j w x| ^ (2 * s / j) ≤ C * lineNormSq s hw hc := by
  have haux (j : ℕ) (hj : 1 ≤ j) : ∃ C : ℝ, 0 < C ∧ ∀ {w : ℝ → ℝ}
      (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w), eLpNorm w ⊤ volume ≤ 1 → (j : ℝ) ≤ s →
      ∫ x, |iteratedDeriv j w x| ^ (2 * s / j) ≤ C * lineNormSq s hw hc := by
    by_cases h : (j : ℝ) ≤ s
    · obtain ⟨C, hC, hc⟩ := real_interpolation_order hj h
      exact ⟨C, hC, fun hw hk ht _ ↦ hc hw hk ht⟩
    · exact ⟨1, one_pos, fun _ _ _ hj' ↦ (h hj').elim⟩
  obtain ⟨A, hA, ha⟩ := real_interpolation_order (k := 1) le_rfl (by norm_num; linarith : (↑(1:ℕ) : ℝ) ≤ s)
  obtain ⟨B, hB, hb⟩ := real_interpolation_order (k := 2) (by decide) (by simpa using hs)
  obtain ⟨D, hD, hd⟩ := haux 3 (by decide)
  refine ⟨A + B + D, by positivity, fun {w} hw hc ht j hj hjs ↦ ?_⟩
  have hj4 : j < 4 := by exact_mod_cast (show (j : ℝ) < (↑(4:ℕ) : ℝ) by push_cast; linarith)
  have hn := lineNormSq_nonneg s hw hc
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl
  · exact (ha hw hc ht).trans (mul_le_mul_of_nonneg_right (by linarith) hn)
  · exact (hb hw hc ht).trans (mul_le_mul_of_nonneg_right (by linarith) hn)
  · exact (hd hw hc ht hjs).trans (mul_le_mul_of_nonneg_right (by linarith) hn)

end Strauss.Ten
