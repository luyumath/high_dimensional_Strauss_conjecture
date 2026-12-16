module

public import Strauss.Ten.Axis

/-! Lemma 5.A2. Tonelli and the two-sided fourth-difference criterion without a prior Sobolev assumption. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- One direction of the physical-space integral in the fourth-difference formula, allowing infinity. -/
def axisEnergy (s : ℝ) (b : V) (f : FourierL2 V) : ℝ≥0∞ :=
  ∫⁻ h in Ioo (0 : ℝ) 1, ‖difference 4 (h • b) f‖ₑ ^ 2 * ENNReal.ofReal (h ^ (-1 - 2 * s))

def fourthEnergy (s : ℝ) (b : OrthonormalBasis ι ℝ V) (f : FourierL2 V) : ℝ≥0∞ :=
  ‖f‖ₑ ^ 2 + ∑ i, axisEnergy s (b i) f

theorem measurable_phaseIntegral (s : ℝ) : Measurable (phaseIntegral s) := by
  unfold phaseIntegral
  apply Measurable.lintegral_prod_right
  unfold Function.uncurry chordEnergy chord
  fun_prop

omit [FiniteDimensional ℝ V] in
theorem measurable_coordFreq (b : V) : Measurable (coordFreq b) := by
  have h : Continuous (coordFreq b) := by unfold coordFreq; fun_prop
  exact h.measurable

theorem aemeasurable_fourth (s : ℝ) (b : V) (f : FourierL2 V) :
    AEMeasurable (Function.uncurry fun h η ↦
      chordEnergy s (coordFreq b η) h * ‖(𝓕 f : FourierL2 V) η‖ₑ ^ 2)
      ((volume.restrict (Ioo 0 1)).prod volume) := by
  have hF : AEMeasurable (fun p : ℝ × V ↦ ‖(𝓕 f : FourierL2 V) p.2‖ₑ ^ 2)
      ((volume.restrict (Ioo 0 1)).prod volume) :=
    (((Lp.aestronglyMeasurable (𝓕 f : FourierL2 V)).eNorm).pow_const 2).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  have hC : Measurable (fun p : ℝ × V ↦ chordEnergy s (coordFreq b p.2) p.1) := by
    have hm := measurable_coordFreq b
    unfold chordEnergy chord
    fun_prop
  exact hC.aemeasurable.mul hF

theorem axisEnergy_eq (s : ℝ) (b : V) (f : FourierL2 V) :
    axisEnergy s b f = ∫⁻ η, phaseIntegral s (coordFreq b η) *
      ‖(𝓕 f : FourierL2 V) η‖ₑ ^ 2 := by
  calc
    _ = ∫⁻ h in Ioo (0 : ℝ) 1, ∫⁻ η, chordEnergy s (coordFreq b η) h *
        ‖(𝓕 f : FourierL2 V) η‖ₑ ^ 2 := by
      refine lintegral_congr fun h ↦ ?_
      rw [enorm_fourth_sq, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun η ↦ mul_right_comm _ _ _
    _ = _ := by
      rw [lintegral_lintegral_swap (aemeasurable_fourth s b f)]
      refine lintegral_congr fun η ↦ ?_
      exact lintegral_mul_const' _ _ (ENNReal.pow_ne_top eNorm_ne_top)

theorem fourthEnergy_eq (s : ℝ) (b : OrthonormalBasis ι ℝ V) (f : FourierL2 V) :
    fourthEnergy s b f = ∫⁻ η, axisFactor s b η * ‖(𝓕 f : FourierL2 V) η‖ₑ ^ 2 := by
  have hm := (Lp.aestronglyMeasurable (𝓕 f : FourierL2 V)).eNorm.pow_const 2
  simp only [fourthEnergy, axisFactor, add_mul, one_mul, Finset.sum_mul, axisEnergy_eq]
  rw [lintegral_add_left' hm, ← Rd.enorm_sq_eq_lintegral, Rd.enorm_fourier_Lp_two]
  congr 1
  exact (lintegral_finsetSum' Finset.univ
    (f := fun i η ↦ phaseIntegral s (coordFreq (b i) η) * ‖(𝓕 f : FourierL2 V) η‖ₑ ^ 2)
    (fun i _ ↦ ((measurable_phaseIntegral s).comp (measurable_coordFreq (b i))).aemeasurable.mul
      hm)).symm

theorem fourth_compare [Nonempty ι] {s : ℝ} (hs : 0 < s) (hs' : s < 4)
    (b : OrthonormalBasis ι ℝ V) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ f : FourierL2 V,
      fourthEnergy s b f ≤ ENNReal.ofReal A * eHsSq s f ∧
      eHsSq s f ≤ ENNReal.ofReal B * fourthEnergy s b f := by
  obtain ⟨A, B, hA, hB, hw⟩ := axis_compare hs hs' b
  refine ⟨A, B, hA, hB, fun f ↦ ?_⟩
  rw [fourthEnergy_eq, eHsSq]
  constructor
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun η ↦ (mul_le_mul_left (hw η).1 _).trans_eq (mul_assoc _ _ _)
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun η ↦ (mul_le_mul_left (hw η).2 _).trans_eq (mul_assoc _ _ _)

theorem memHs_iff_fourth [Nonempty ι] {s : ℝ} (hs : 0 < s) (hs' : s < 4)
    (b : OrthonormalBasis ι ℝ V) (f : FourierL2 V) :
    MemHs s f ↔ fourthEnergy s b f < ⊤ := by
  obtain ⟨A, B, _, _, h⟩ := fourth_compare hs hs' b
  rw [← eHsSq_lt_top_iff]
  exact ⟨fun hf ↦ (h f).1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf),
    fun hf ↦ (h f).2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)⟩


theorem axisEnergy_physical (s : ℝ) (b : V) {f : FourierL2 V} {g : V → ℂ} (hf : f =ᵐ[volume] g) :
    axisEnergy s b f = ∫⁻ h in Ioo (0 : ℝ) 1,
      (∫⁻ x, ‖Rd.higherDiff 4 (h • b) g x‖ₑ ^ 2) * ENNReal.ofReal (h ^ (-1 - 2 * s)) := by
  unfold axisEnergy
  simp_rw [enorm_fourth_eq_physical hf]

theorem fourthEnergy_line (s : ℝ) {f : FourierL2 ℝ} {g : ℝ → ℂ} (hf : f =ᵐ[volume] g) :
    fourthEnergy s (OrthonormalBasis.singleton Unit ℝ) f = ‖f‖ₑ ^ 2 +
      ∫⁻ h in Ioo (0 : ℝ) 1,
        (∫⁻ x, ‖Rd.higherDiff 4 h g x‖ₑ ^ 2) * ENNReal.ofReal (h ^ (-1 - 2 * s)) := by
  rw [fourthEnergy, Fintype.sum_unique, OrthonormalBasis.singleton_apply, axisEnergy_physical s 1 hf]
  simp only [smul_eq_mul, mul_one]

theorem fourthEnergy_space (s : ℝ) {f : FourierL2 (Space n)} {g : Space n → ℂ}
    (hf : f =ᵐ[volume] g) :
    fourthEnergy s (EuclideanSpace.basisFun (Fin n) ℝ) f = ‖f‖ₑ ^ 2 +
      ∑ i : Fin n, ∫⁻ h in Ioo (0 : ℝ) 1,
        (∫⁻ x, ‖Rd.higherDiff 4 (h • EuclideanSpace.single i (1 : ℝ)) g x‖ₑ ^ 2) *
          ENNReal.ofReal (h ^ (-1 - 2 * s)) := by
  simp only [fourthEnergy, EuclideanSpace.basisFun_apply, axisEnergy_physical s _ hf]

end Strauss.Ten
