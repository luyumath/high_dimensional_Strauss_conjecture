module
public import Strauss.Weak.Integrability
public import Strauss.Weak.Representative

/-! The local spacetime bound in Section 1.5, using the same representatives at all times. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Strauss
namespace Weak

variable {n : ℕ} {p : ℝ} {U : ℝ × Space n → ℝ}
  {u : ℝ → Lp ℝ (ENNReal.ofReal p) (volume : Measure (Space n))}

/-- Rewrite the spatial integral using the given class at this particular time. -/
theorem RepresentsOn.slice_power (h : RepresentsOn p time u U) (hp : 0 < p)
    {t : ℝ} (ht : t ∈ time) :
    (∫⁻ x, ‖U (t, x)‖ₑ ^ p) = ‖u t‖ₑ ^ p :=
  have hm := (MemLp.ae_eq (h t ht).symm (Lp.memLp (u t))).aestronglyMeasurable
  have he : ‖u t‖ₑ = eLpNorm' (fun x => U (t, x)) p volume := by
    rw [Lp.eNorm_def, ← eLpNorm_congr_ae (h t ht),
      eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hm,
      ENNReal.toReal_ofReal hp.le]
  (lintegral_rpow_eNorm_eq_rpow_eLpNorm' (f := fun x => U (t, x)) hp).trans
    (congrArg (fun a : ℝ≥0∞ => a ^ p) he.symm)

/-- Joint measurability is required on the closed half-line only. -/
theorem aemeasurable_on_time
    (h : Measurable ((time ×ˢ (univ : Set (Space n))).domRestrict U)) :
    AEMeasurable U (spaceTimeMeasure n) := by
  rw [spaceTimeMeasure_eq]
  exact aemeasurable_restrict_of_measurable_subtype (measurableSet_Ici.prod MeasurableSet.univ) h

theorem restrict_slab (n : ℕ) (T : ℝ) :
    (spaceTimeMeasure n).restrict (Icc 0 T ×ˢ univ) =
      (volume.restrict (Icc 0 T)).prod (volume : Measure (Space n)) := by
  rw [spaceTimeMeasure_eq, Measure.restrict_prod_eq_prod_univ]
  exact Measure.restrict_restrict_of_subset (prod_mono Icc_subset_Ici_self (Subset.refl _))

/-- Tonelli and the maximum on the time interval give the bound in Section 1.5.
The same estimate controls every spatial ball, with no dependence on its radius. -/
theorem RepresentsOn.slab_bound (h : RepresentsOn p time u U) (hp : 1 ≤ p) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    ContinuousOn u time → ∀ T : ℝ, 0 < T →
      ∃ s ∈ Icc 0 T, IsMaxOn (fun t => ‖u t‖) (Icc 0 T) s ∧
        (∫⁻ z in Icc 0 T ×ˢ univ, ‖U z‖ₑ ^ p ∂spaceTimeMeasure n) ≤
          ENNReal.ofReal T * ‖u s‖ₑ ^ p :=
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  fun hu T hT =>
    have hp₀ := zero_lt_one.trans_le hp
    have hmax := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le)
      (hu.norm.mono Icc_subset_Ici_self)
    let ⟨s, hs, hms⟩ := hmax
    have hbound : ∀ᵐ t ∂volume.restrict (Icc 0 T),
        (∫⁻ x, ‖U (t, x)‖ₑ ^ p) ≤ ‖u s‖ₑ ^ p :=
      (ae_restrict_mem measurableSet_Icc).mono fun t ht =>
        (h.slice_power hp₀ ht.1).trans_le (ENNReal.rpow_le_rpow
          (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (hms ht)) hp₀.le)
    ⟨s, hs, hms, by
      rw [restrict_slab]
      exact (lintegral_prod_le _).trans ((lintegral_mono_ae hbound).trans_eq
        (by rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm]))⟩

/-- A continuous Lᵖ trajectory represented at every time supplies condition (1) in 1.5. -/
theorem RepresentsOn.localPower (h : RepresentsOn p time u U) (hp : 1 ≤ p)
    (hm : Measurable ((time ×ˢ (univ : Set (Space n))).domRestrict U)) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    ContinuousOn u time → LocalPower p U :=
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  fun hu T R hT _ =>
    have hp₀ := zero_lt_one.trans_le hp
    let ⟨s, _, _, hbound⟩ := h.slab_bound hp hu T hT
    have hfin := hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hp₀.le (by rw [Lp.eNorm_def]; exact Lp.eLpNorm_ne_top _)))
    have hslab : MemLp U (ENNReal.ofReal p)
        ((spaceTimeMeasure n).restrict (Icc 0 T ×ˢ univ)) :=
      have hU := (aemeasurable_on_time hm).restrict
        (s := Icc (0 : ℝ) T ×ˢ (univ : Set (Space n)))
      memLp_iff.mpr <|
        (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp₀).ne'
          ENNReal.ofReal_ne_top hU.aestronglyMeasurable).mpr
          (by simpa only [ENNReal.toReal_ofReal hp₀.le] using hfin)
    hslab.mono_measure (Measure.restrict_mono
      (prod_mono (Subset.refl _) (subset_univ _)) le_rfl)

end Weak

end Strauss
end
