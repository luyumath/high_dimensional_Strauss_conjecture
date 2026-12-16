module

public import Strauss.Ten.TaylorProduct

/-! Lemma 5.A4. Uniformity in the five displacements and the iterated real integrals. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {w : ℝ → ℝ} {m : ℕ} {s : ℝ}

theorem taylor_order (hs : 2 < s) (hs' : s < 4) (h3 : s ≠ 3) :
    (⌊s⌋₊ : ℝ) < s ∧ s < (⌊s⌋₊ : ℝ) + 1 := by
  have hs0 : 0 ≤ s := by linarith
  refine ⟨?_, Nat.lt_floor_add_one s⟩
  rcases lt_or_gt_of_ne h3 with h | h
  · have hm : ⌊s⌋₊ = 2 := (Nat.floor_eq_iff hs0).mpr (by norm_num; constructor <;> linarith)
    simpa only [hm, Nat.cast_ofNat] using hs
  · have hm : ⌊s⌋₊ = 3 := (Nat.floor_eq_iff hs0).mpr (by norm_num; constructor <;> linarith)
    simpa only [hm, Nat.cast_ofNat] using h

def taylorControl (s : ℝ) (m : ℕ) : ℝ :=
  4 ^ (2*s) * (1 + (phaseRemainderIntegral s m).toReal)

theorem taylorControl_pos (s : ℝ) (m : ℕ) : 0 < taylorControl s m := by
  unfold taylorControl
  positivity

theorem taylor_total_le (hm : (m : ℝ) < s) (hs : s < (m : ℝ) + 1)
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) {l : ℝ} (hl : 0 ≤ l) (hl4 : l ≤ 4) :
    ∫⁻ x, ∫⁻ h in Ioi (0 : ℝ), ENNReal.ofReal (taylorIntegrand s m w l x h) ≤
      ENNReal.ofReal (taylorControl s m * lineNormSq s hw hc) := by
  have hs0 := (Nat.cast_nonneg m).trans hm.le
  rw [taylor_product hm hs hw hc hl, ENNReal.ofReal_mul (taylorControl_pos _ _).le,
    (lineNormSq_spec hs0 hw hc).2, taylorControl,
    ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 4) _),
    ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal (phaseRemainderIntegral_lt_top hm hs).ne]
  exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow hl hl4 (by positivity))) le_add_self) (lineHomogeneousSq_le hs0 _)

theorem taylor_integrable_bound (hm : (m : ℝ) < s) (hs : s < (m : ℝ) + 1)
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) {l : ℝ} (hl : 0 ≤ l) (hl4 : l ≤ 4) :
    Integrable (Function.uncurry (taylorIntegrand s m w l))
      (volume.prod (volume.restrict (Ioi 0))) ∧
    (∫ x, ∫ h in Ioi (0 : ℝ), taylorIntegrand s m w l x h) ≤
      taylorControl s m * lineNormSq s hw hc := by
  let μ : Measure (ℝ × ℝ) := volume.prod (volume.restrict (Ioi 0))
  let f := Function.uncurry (taylorIntegrand s m w l)
  have hf : Measurable f := measurable_taylorIntegrand s m hw l
  have hnn : 0 ≤ᵐ[μ] f := by
    have hp : ∀ᵐ p : ℝ × ℝ ∂μ, 0 < p.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hp] with p h
    exact div_nonneg (sq_nonneg _) (Real.rpow_nonneg h.le _)
  have hb : ∫⁻ p, ENNReal.ofReal (f p) ∂μ ≤
      ENNReal.ofReal (taylorControl s m * lineNormSq s hw hc) := by
    rw [show μ = volume.prod (volume.restrict (Ioi (0:ℝ))) from rfl,
      lintegral_prod _ hf.ennreal_ofReal.aemeasurable]
    exact taylor_total_le hm hs hw hc hl hl4
  have hi : Integrable f μ := ⟨hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hnn).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [integral_integral (f := taylorIntegrand s m w l) hi]
  change (∫ p, f p ∂μ) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae hnn hf.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (taylorControl_pos _ _).le (lineNormSq_nonneg _ _ _)) hb

theorem taylorL2 (hs : 2 < s) (hs' : s < 4) (h3 : s ≠ 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w),
      ∀ l : ℕ, l ≤ 4 →
      (∀ᵐ x ∂volume, IntegrableOn (taylorIntegrand s ⌊s⌋₊ w l x) (Ioi 0)) ∧
      Integrable (fun x ↦ ∫ h in Ioi (0 : ℝ), taylorIntegrand s ⌊s⌋₊ w l x h) ∧
      (∫ x, ∫ h in Ioi (0 : ℝ),
        |w (x + l*h) - taylorAt ⌊s⌋₊ w x (l*h)| ^ 2 / h ^ (1 + 2*s)) ≤
        C * lineNormSq s hw hc := by
  obtain ⟨hm, hms⟩ := taylor_order hs hs' h3
  refine ⟨_, taylorControl_pos s ⌊s⌋₊, fun {w} hw hc l hl ↦ ?_⟩
  obtain ⟨hi, hb⟩ := taylor_integrable_bound hm hms hw hc (Nat.cast_nonneg l) (by exact_mod_cast hl)
  exact ⟨hi.prod_right_ae, hi.integral_prod_left, hb⟩

end Strauss.Ten
