module

public import Strauss.Ten.SmoothSum

/-! The square function in Lemma 5.A3 (1), with finiteness proved before choosing a frequency. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal LineDeriv

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {k : ℕ}

theorem dyadic_add (a b : ℝ) (l : ℕ) :
    dyadic (a + b) l = dyadic a l * dyadic b l := by
  rw [dyadic, dyadic, dyadic, add_mul, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]

def weightedSquare (a : ℝ) (v : ℕ → ℂ) : ℝ≥0∞ :=
  ∑' l, ENNReal.ofReal ((dyadic a l * ‖v l‖) ^ 2)

theorem summable_of_weightedSquare {a : ℝ} {v : ℕ → ℂ} (hv : weightedSquare a v < ⊤) :
    Summable (fun l ↦ (dyadic a l * ‖v l‖) ^ 2) := by
  unfold weightedSquare at hv
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hv.ne

theorem weightedSquare_eq {a : ℝ} {v : ℕ → ℂ} (hv : weightedSquare a v < ⊤) :
    weightedSquare a v = ENNReal.ofReal (∑' l, (dyadic a l * ‖v l‖) ^ 2) :=
  (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (summable_of_weightedSquare hv)).symm

def derivSeq (m : Fin k → Space n) (u : 𝓢(Space n, ℂ)) (x : Space n) (l : ℕ) : ℂ :=
  (∂^{m} (smoothBlock l u)) x

/-- The square of the manuscript's B, for k successive directional derivatives. -/
def derivSquare (s : ℝ) (m : Fin k → Space n) (u : 𝓢(Space n, ℂ)) (x : Space n) : ℝ≥0∞ :=
  weightedSquare (s - k) (derivSeq m u x)

theorem measurable_derivSquare (s : ℝ) (m : Fin k → Space n) (u : 𝓢(Space n, ℂ)) :
    Measurable (derivSquare s m u) := by
  unfold derivSquare weightedSquare derivSeq
  exact Measurable.tsum fun l ↦ ENNReal.measurable_ofReal.comp
    ((measurable_const.mul (∂^{m} (smoothBlock l u)).continuous.norm.measurable).pow_const 2)

theorem lintegral_derivSquare (s : ℝ) (m : Fin k → Space n) (u : 𝓢(Space n, ℂ)) :
    ∫⁻ x, derivSquare s m u x =
      ∑' l, ENNReal.ofReal (dyadic (s - k) l ^ 2) *
        ‖(∂^{m} (smoothBlock l u)).toLp 2‖ₑ ^ 2 := by
  unfold derivSquare weightedSquare derivSeq
  rw [lintegral_tsum]
  · refine tsum_congr fun l ↦ ?_
    simp_rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, schwartz_sq_eq]
  · exact fun l ↦ (ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (∂^{m} (smoothBlock l u)).continuous.norm.measurable).pow_const
        2)).aemeasurable

theorem derivSquare_besov (m : Fin k → Space n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ) (u : 𝓢(Space n, ℂ)),
      ∫⁻ x, derivSquare s m u x ≤ ENNReal.ofReal C * eBesovTwoSq s (u.toLp 2) := by
  obtain ⟨C, hC, h⟩ := smoothBlock_deriv_two m
  refine ⟨C ^ 2, pow_pos hC _, fun s u ↦ ?_⟩
  rw [lintegral_derivSquare, eBesovTwoSq, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun l ↦ ?_
  have he : dyadic (s - k) l * dyadic k l = dyadic s l := by
    rw [← dyadic_add, sub_add_cancel]
  have hle := mul_le_mul_of_nonneg_left (h l u) (dyadic_pos (s - k) l).le
  rw [← mul_assoc, mul_left_comm (dyadic (s - k) l), he] at hle
  have ht := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
    (mul_nonneg (dyadic_pos _ _).le (norm_nonneg _)) hle 2)
  simpa only [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm, mul_assoc] using ht

theorem derivSquare_le (s : ℝ) (m : Fin k → Space n) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : 𝓢(Space n, ℂ),
      ∫⁻ x, derivSquare s m u x ≤ ENNReal.ofReal C * eHsSq s (u.toLp 2) := by
  obtain ⟨C, hC, h⟩ := derivSquare_besov m
  obtain ⟨_, D, _, hD, hd⟩ := besovTwo_compare (n := n) s
  refine ⟨C * D, mul_pos hC hD, fun u ↦ (h s u).trans ?_⟩
  rw [ENNReal.ofReal_mul hC.le, mul_assoc]
  exact mul_le_mul_right (hd _).2 _

theorem derivSquare_ae {s : ℝ} (hs : 0 ≤ s) (m : Fin k → Space n) (u : 𝓢(Space n, ℂ)) :
    ∀ᵐ x ∂volume, derivSquare s m u x < ⊤ := by
  obtain ⟨C, _, hc⟩ := derivSquare_le s m
  exact ae_lt_top (measurable_derivSquare s m u)
    ((hc u).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((eHsSq_lt_top_iff _ _).mpr (memHs_schwartz hs u)))).ne

end Strauss.Ten
