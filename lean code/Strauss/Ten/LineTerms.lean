module

public import Strauss.Ten.LocalSupport

/-! Representatives and the two terms of the line difference characterization. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set Filter
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

variable {s : ℝ} {w w' : ℝ → ℂ} {r : ℝ≥0∞}

theorem lineDifferenceSq_congr (s : ℝ) (r : ℝ≥0∞) (he : w =ᵐ[volume] w') :
    lineDifferenceSq s r w = lineDifferenceSq s r w' := by
  refine lintegral_congr fun h ↦ ?_
  rw [eLpNorm_congr_ae (show Rd.higherDiff 4 h w =ᵐ[volume] Rd.higherDiff 4 h w' from
    Rd.higherDiff_congr_ae he 4 h)]

theorem eLpNorm_two_sq {V : Type*} [MeasurableSpace V] {μ : Measure V}
    {g : V → ℂ} (hg : AEStronglyMeasurable g μ) :
    eLpNorm g 2 μ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ := by
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
    eLpNorm_rpow_eq hg (p := 2) two_ne_zero ENNReal.ofNat_ne_top

theorem lineDifferenceSq_physical (s : ℝ) (hw : AEStronglyMeasurable w volume) :
    lineDifferenceSq s 2 w = ∫⁻ h in Ioo (0:ℝ) 1,
      (∫⁻ x, ‖Rd.higherDiff 4 h w x‖ₑ ^ 2) * ENNReal.ofReal (h ^ (-1 - 2 * s)) := by
  refine lintegral_congr fun h ↦ ?_
  have hm : AEStronglyMeasurable (Rd.higherDiff 4 h w) volume :=
    Rd.aestronglyMeasurable_higherDiff hw _ _
  rw [eLpNorm_two_sq hm]

theorem fourthEnergy_line_eq (s : ℝ) {f : FourierL2 ℝ} (he : f =ᵐ[volume] w) :
    fourthEnergy s (OrthonormalBasis.singleton Unit ℝ) f =
      eLpNorm w 2 volume ^ 2 + lineDifferenceSq s 2 w := by
  rw [fourthEnergy_line s he, Lp.eNorm_def, eLpNorm_congr_ae he,
    lineDifferenceSq_physical s ((Lp.aestronglyMeasurable f).congr he)]

variable [Fact (1 ≤ r)] {u : SpatialLp 1 r}

omit [Fact (1 ≤ r)] in
theorem eLpNorm_line_rep (q : ℝ≥0∞) (he : (⇑u ∘ lineCoord.symm) =ᵐ[volume] w) :
    eLpNorm w q volume = eLpNorm u q volume :=
  (eLpNorm_congr_ae he.symm).trans
    (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable u) lineCoord.symm.measurePreserving)

theorem lineLift_rep (r : ℝ≥0∞) [Fact (1 ≤ r)] (v : 𝓢(ℝ, ℂ)) :
    (⇑((lineLift v).toLp r) ∘ lineCoord.symm) =ᵐ[volume] v := by
  have he := lineCoord.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp
    ((lineLift v).coeFn_toLp r volume)
  simpa only [Function.comp_def, lineLift_apply, LinearIsometryEquiv.apply_symm_apply] using he

theorem local_line_top (ht : r ≠ ⊤) (hs : r.toReal⁻¹ < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SpatialLp 1 r, lpBesov s ht u < ⊤ →
      ∀ w : ℝ → ℂ, (⇑u ∘ lineCoord.symm) =ᵐ[volume] w →
        eLpNorm w ⊤ volume ≤ ENNReal.ofReal C * lpBesov s ht u := by
  obtain ⟨C,hC,h⟩ := lpBesov_line_top ht hs
  exact ⟨C,hC,fun u hu _ he ↦ (eLpNorm_line_rep ⊤ he).trans_le (h u hu)⟩

omit [Fact (1 ≤ r)] in
theorem local_line_memLp_two (hr : 2 ≤ r) (he : (⇑u ∘ lineCoord.symm) =ᵐ[volume] w)
    {a H : ℝ} (hw : Function.support w ⊆ Icc a (a+H)) : MemLp w 2 volume := by
  have hm := ((Lp.aestronglyMeasurable u).comp_measurePreserving
    lineCoord.symm.measurePreserving).congr he
  refine (local_base_two hr hm hw).trans_lt ?_
  rw [eLpNorm_line_rep _ he]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (intervalFactor_ne_top H hr))
    (Lp.memLp u).eLpNorm_lt_top

end Strauss.Ten
