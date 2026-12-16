module

public import Strauss.Ten.UnitDual
public import Strauss.Ten.Vendor.TauCompat.Wave436.MeasureTheory.Function.LpSeminorm.Lintegral

/-! Lemma 5.A7. Exhaustion of time, negative time and the original integral representative. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Set Filter
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


theorem eLpNorm_line_exhaustion {a : ℝ≥0∞} {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g volume) :
    eLpNorm g a volume = ⨆ N : ℕ, eLpNorm g a (volume.restrict (Icc (-(N:ℝ)) N)) := by
  let S := fun N : ℕ ↦ Icc (-(N:ℝ)) (N:ℝ)
  have hm : Monotone S := fun m n h ↦ Icc_subset_Icc
    (neg_le_neg (Nat.cast_le.mpr h)) (Nat.cast_le.mpr h)
  have hs : (fun t ↦ ⨆ N, (S N).indicator g t) = g := by
    funext t
    refine le_antisymm (iSup_le fun N ↦ indicator_le_self _ g t) ?_
    obtain ⟨N,hN⟩ := exists_nat_ge |t|
    exact le_iSup_of_le N (indicator_of_mem (show t ∈ S N from abs_le.mp hN) g).symm.le
  have ht := eLpNorm_iSup_eq_iSup_eLpNorm (p := a) (f := fun N ↦ (S N).indicator g)
    (fun _ ↦ hg.indicator measurableSet_Icc)
    (Eventually.of_forall fun t _ _ h ↦ indicator_le_indicator_of_subset (hm h) bot_le t)
  rw [hs] at ht
  exact ht.trans (congrArg iSup (funext fun _ ↦
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet))

theorem waveMixed_reverse {G : ℝ → L2 n} (hG : AEStronglyMeasurable G volume) (a r : ℝ≥0∞) :
    waveMixed (fun t ↦ G (-t)) a r volume = waveMixed G a r volume :=
  eLpNorm_comp_measurePreserving (measurable_spatial hG r).aestronglyMeasurable
    (Measure.measurePreserving_neg volume)

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3) {χ : Space 10 → ℝ}

theorem IsWaveCut.unit_wave (hc : IsWaveCut χ) (f : L2 10) :
    waveMixed (fun t ↦ hc.propagator t f) (ENNReal.ofReal p) (eRho0 p h₂ h₃) volume ≤
      hc.unitCost p h₂ h₃ * ‖f‖ₑ := by
  unfold waveMixed
  rw [eLpNorm_line_exhaustion (measurable_spatial
    (hc.continuous_propagator f).aestronglyMeasurable _)]
  exact iSup_le fun _ ↦ hc.unit_restrict p h₂ h₃ measurableSet_Icc f

theorem IsWaveCut.unit_wave_neg (hc : IsWaveCut χ) (f : L2 10) :
    waveMixed (fun t ↦ hc.propagator (-t) f) (ENNReal.ofReal p) (eRho0 p h₂ h₃) volume ≤
      hc.unitCost p h₂ h₃ * ‖f‖ₑ :=
  (waveMixed_reverse (hc.continuous_propagator f).aestronglyMeasurable _ _).trans_le
    (hc.unit_wave p h₂ h₃ f)

/-- The same constant works for both signs of time and every L² datum. -/
theorem unitWave {χ : Space 10 → ℝ} (hc : IsWaveCut χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : L2 10,
      eLpNorm (fun t ↦ eLpNorm (unitIntegral χ t f) (eRho0 p h₂ h₃) volume)
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal C * ‖f‖ₑ ∧
      eLpNorm (fun t ↦ eLpNorm (unitIntegral χ (-t) f) (eRho0 p h₂ h₃) volume)
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal C * ‖f‖ₑ := by
  refine ⟨1 + (hc.unitCost p h₂ h₃).toReal, by positivity, fun f ↦ ?_⟩
  have he (t : ℝ) : eLpNorm (unitIntegral χ t f) (eRho0 p h₂ h₃) volume =
      eLpNorm (hc.propagator t f) (eRho0 p h₂ h₃) volume :=
    eLpNorm_congr_ae (hc.propagator_integral t f).symm
  have hC : hc.unitCost p h₂ h₃ ≤ ENNReal.ofReal (1 + (hc.unitCost p h₂ h₃).toReal) :=
    (ENNReal.ofReal_toReal (hc.unitCost_ne_top p h₂ h₃)).symm.trans_le
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one))
  simp_rw [he]
  exact ⟨(hc.unit_wave p h₂ h₃ f).trans (mul_le_mul_left hC _),
    (hc.unit_wave_neg p h₂ h₃ f).trans (mul_le_mul_left hC _)⟩

end Strauss.Ten
