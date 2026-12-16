module

public import Strauss.Ten.LineTerms

/-! The supported-line Hˢ bound obtained from both terms of the fourth difference formula. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set Filter
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

variable {s : ℝ} {r : ℝ≥0∞} [Fact (1 ≤ r)]

theorem local_line_fourth (hr : 2 ≤ r) (ht : r ≠ ⊤) (hs : 0 < s) (hs' : s < 4) (H : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : SpatialLp 1 r, lpBesov s ht u < ⊤ →
      ∀ (w : ℝ → ℂ), (⇑u ∘ lineCoord.symm) =ᵐ[volume] w →
      ∀ a : ℝ, Function.support w ⊆ Icc a (a+H) →
      ∀ f : FourierL2 ℝ, f =ᵐ[volume] w →
        fourthEnergy s (OrthonormalBasis.singleton Unit ℝ) f ≤ C * lpBesov s ht u ^ 2 := by
  obtain ⟨B,hB,h⟩ := blockSum_line hs hs' ht
  let A := ENNReal.ofReal (embedConst s)
  let F := intervalFactor H r
  have hF : F ≠ ⊤ := intervalFactor_ne_top H hr
  refine ⟨(F*A) ^ 2 + F ^ 2 * B, ENNReal.add_ne_top.mpr
    ⟨ENNReal.pow_ne_top (ENNReal.mul_ne_top hF ENNReal.ofReal_ne_top),
      ENNReal.mul_ne_top (ENNReal.pow_ne_top hF) hB⟩, ?_⟩
  intro u hu w he a hw f hf
  have hm := (Lp.aestronglyMeasurable f).congr hf
  have hm₀ : eLpNorm w 2 volume ≤ F*A * lpBesov s ht u := by
    refine (local_base_two hr hm hw).trans ?_
    rw [eLpNorm_line_rep r he, ← Lp.eNorm_def, mul_assoc]
    exact mul_le_mul_right (lpBesov_self hs ht u hu) _
  rw [fourthEnergy_line_eq s hf, add_mul, ← mul_pow]
  refine add_le_add (pow_le_pow_left₀ bot_le hm₀ _) ((local_difference_two hr hm hw s).trans ?_)
  rw [← lineDifferenceSq_congr s r he, mul_assoc]
  exact mul_le_mul_right (h u) _

theorem local_line_hs (hr : 2 ≤ r) (ht : r ≠ ⊤) (hs : 0 < s) (hs' : s < 4) (H : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : SpatialLp 1 r, lpBesov s ht u < ⊤ →
      ∀ (w : ℝ → ℂ), (⇑u ∘ lineCoord.symm) =ᵐ[volume] w →
      ∀ a : ℝ, Function.support w ⊆ Icc a (a+H) →
      ∃ hm : MemLp w 2 volume, MemHs s (hm.toLp w) ∧
        eHsSq s (hm.toLp w) ≤ C * lpBesov s ht u ^ 2 := by
  obtain ⟨C,hC,h⟩ := local_line_fourth hr ht hs hs' H
  obtain ⟨_,B,_,_,hB⟩ := fourth_compare hs hs' (OrthonormalBasis.singleton Unit ℝ)
  refine ⟨ENNReal.ofReal B * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC, ?_⟩
  intro u hu w he a hw
  have hm := local_line_memLp_two hr he hw
  have hf := h u hu w he a hw (hm.toLp w) hm.coeFn_toLp
  have hd := (hB _).2.trans (mul_le_mul_right hf _)
  rw [← mul_assoc] at hd
  refine ⟨hm,(eHsSq_lt_top_iff s _).mp (hd.trans_lt ?_),hd⟩
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lt_top_iff_ne_top.mpr hC)) (lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top hu.ne))

theorem smooth_line_top (ht : r ≠ ⊤) (hs : r.toReal⁻¹ < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : 𝓢(ℝ, ℂ),
      eLpNorm v ⊤ volume ≤ ENNReal.ofReal C * smoothBesov s r (lineLift v) := by
  obtain ⟨C,hC,h⟩ := local_line_top ht hs
  refine ⟨C,hC,fun v ↦ ?_⟩
  rw [← lpBesov_smooth s ht]
  exact h _ (by rw [lpBesov_smooth]; exact smoothBesov_lt_top _ ht _) _ (lineLift_rep r v)

theorem smooth_line_hs (hr : 2 ≤ r) (ht : r ≠ ⊤) (hs : 0 < s) (hs' : s < 4) (H : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (v : 𝓢(ℝ, ℂ)) (a : ℝ), Function.support (⇑v) ⊆ Icc a (a+H) →
      MemHs s (v.toLp 2) ∧ eHsSq s (v.toLp 2) ≤ C * smoothBesov s r (lineLift v) ^ 2 := by
  obtain ⟨C,hC,h⟩ := local_line_hs hr ht hs hs' H
  refine ⟨C,hC,fun v a hv ↦ ?_⟩
  have hu : lpBesov s ht ((lineLift v).toLp r) < ⊤ := by
    rw [lpBesov_smooth]
    exact smoothBesov_lt_top _ ht _
  obtain ⟨hm,hf,hd⟩ := h _ hu _ (lineLift_rep r v) a hv
  rw [lpBesov_smooth] at hd
  exact ⟨hf,hd⟩

end Strauss.Ten
