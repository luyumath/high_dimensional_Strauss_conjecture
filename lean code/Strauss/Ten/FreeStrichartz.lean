module

public import Strauss.Ten.TestPair
public import Strauss.Ten.SpatialCast

/-! Lemma 5.A9 and the homogeneous estimate in §5 on the positive half-line. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal


namespace Strauss.Ten
open Strauss.Free

/- The Bochner realization is needed already for the two limits in 5.A9. -/
section
variable {n : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {μ : Measure ℝ}
  {U V : ℝ → L2 n} {v w : ℝ → SpatialLp n r}

def waveCast (r : ℝ≥0∞) [Fact (1 ≤ r)] (U : ℝ → L2 n) (t : ℝ) :=
  spatialValue r (U t)

def Represents (μ : Measure ℝ) (v : ℝ → SpatialLp n r) (U : ℝ → L2 n) : Prop :=
  ∀ᵐ t ∂μ, ⇑(v t) =ᵐ[volume] ⇑(U t)

omit [Fact (1 ≤ r)] in
theorem represents_add (h : Represents μ v U) (h' : Represents μ w V) :
    Represents μ (v+w) (U+V) := by
  filter_upwards [h,h'] with t ht ht'
  exact (Lp.coeFn_add (v t) (w t)).trans ((ht.add ht').trans (Lp.coeFn_add (U t) (V t)).symm)

omit [Fact (1 ≤ r)] in
theorem represents_sub (h : Represents μ v U) (h' : Represents μ w V) :
    Represents μ (v-w) (U-V) := by
  filter_upwards [h,h'] with t ht ht'
  exact (Lp.coeFn_sub (v t) (w t)).trans ((ht.sub ht').trans (Lp.coeFn_sub (U t) (V t)).symm)

theorem waveCast_meas (hr : r ≠ ⊤) (hU : AEStronglyMeasurable U μ) :
    AEStronglyMeasurable (waveCast r U) μ := spatialValue_meas hr hU

theorem represents_eLpNorm (h : Represents μ v U) (hv : AEStronglyMeasurable v μ) (a : ℝ≥0∞) :
    eLpNorm v a μ = waveMixed U a r μ := by
  rw [← eLpNorm_eNorm _ hv]
  exact eLpNorm_congr_ae (h.mono fun _ ht ↦ (Lp.eNorm_def _).trans (eLpNorm_congr_ae ht))

end

/-- Lebesgue measure on the manuscript's time interval I. -/
abbrev forwardTime : Measure ℝ := volume.restrict (Set.Ici 0)

def gradientNorm {n : ℕ} (h : L2 n) : ℝ≥0∞ := gradientSq h ^ (2 : ℝ)⁻¹

theorem gradientNorm_sq {n : ℕ} (h : L2 n) : gradientNorm h ^ 2 = gradientSq h := by
  rw [gradientNorm,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow two_ne_zero]

theorem gradientNorm_ne_top {n : ℕ} {h : L2 n} (hh : MemHs 1 h) : gradientNorm h ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg (by positivity) (gradientSq_ne_top hh)

theorem gradientNorm_zero {n : ℕ} : gradientNorm (0 : L2 n) = 0 := by
  have h : gradientSq (0 : L2 n) = 0 := by
    rw [gradientSq,FourierTransform.fourier_zero]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Space n))] with η he
    rw [he,Pi.zero_apply]
    simp
  rw [gradientNorm,h,ENNReal.zero_rpow_of_pos (by positivity)]

theorem bandEnergy_le (h k : L2 10) :
    ∑' j, bandEnergy h k j ≤ (4 * homOverlap : ℝ≥0∞) * (gradientNorm h + ‖k‖ₑ) ^ 2 := by
  refine (bandEnergy_total h k).trans ?_
  rw [add_sq,gradientNorm_sq,mul_add _ _ (‖k‖ₑ ^ 2)]
  exact add_le_add (mul_le_mul_right le_self_add _)
    (mul_le_mul_left (le_mul_of_one_le_left bot_le (by norm_num : (1:ℝ≥0∞) ≤ 4)) _)

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)

def freePrice : ℝ≥0∞ := (bandPrice p h₂ h₃ * (4 * homOverlap)) ^ (2 : ℝ)⁻¹

theorem freePrice_ne_top : freePrice p h₂ h₃ ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top (bandPrice_ne_top p h₂ h₃) (by finiteness))

def freeCost : ℝ := 1 + (freePrice p h₂ h₃).toReal

theorem freeCost_pos : 0 < freeCost p h₂ h₃ := by unfold freeCost; positivity

theorem freePrice_le : freePrice p h₂ h₃ ≤ ENNReal.ofReal (freeCost p h₂ h₃) :=
  (ENNReal.ofReal_toReal (freePrice_ne_top p h₂ h₃)).symm.trans_le
    (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one))

theorem wave_mixed_bound (h k : L2 10) {μ : Measure ℝ} (hμ : μ ≤ volume) :
    waveMixed (fun t ↦ wave t h k) (ENNReal.ofReal p) (eRho0 p h₂ h₃) μ ≤
      ENNReal.ofReal (freeCost p h₂ h₃) * (gradientNorm h + ‖k‖ₑ) := by
  -- The estimate is stated in extended norms for general L² displacement.
  -- In its finite case Plancherel recovers exactly the H¹ datum of 5.A9.
  by_cases hg : gradientNorm h = ⊤
  · rw [hg,top_add,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (freeCost_pos p h₂ h₃)).ne']
    exact le_top
  have hh : MemHs 1 h := by
    have hsq : eHsSq 1 h = ‖h‖ₑ ^ 2 + gradientSq h := by
      rw [eHsSq,← Rd.enorm_fourier_Lp_two h,Rd.enorm_sq_eq_lintegral,gradientSq,
        ← lintegral_add_left' ((Lp.aestronglyMeasurable _).eNorm.pow_const 2)]
      refine lintegral_congr fun η ↦ ?_
      rw [weight_space,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity),
        ENNReal.ofReal_add zero_le_one (sq_nonneg _),ENNReal.ofReal_one,add_mul,one_mul]
    rw [← eHsSq_lt_top_iff,hsq,← gradientNorm_sq,ENNReal.add_lt_top]
    exact ⟨(ENNReal.pow_ne_top eNorm_ne_top).lt_top,(ENNReal.pow_ne_top hg).lt_top⟩
  let a := ENNReal.ofReal p
  let r := eRho0 p h₂ h₃
  have ha : 2 ≤ a := time_two_le p h₂
  let : Fact (1 ≤ a) := ⟨ENNReal.one_lt_two.le.trans ha⟩
  let A := ENNReal.ofReal (freeCost p h₂ h₃) * (gradientNorm h + ‖k‖ₑ)
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨hg,eNorm_ne_top⟩)
  -- Take the symmetric windows in the actual mixed Bochner space.
  have windows (l : ℕ) : ∃ v : Lp (SpatialLp 10 r) a μ,
      Represents μ (⇑v) (annularPartial h k l) ∧ ‖v‖ₑ ≤ A := by
    have hb : waveMixed (annularPartial h k l) a r μ ≤ A := by
      refine le_trans ?_ (mul_le_mul_left (freePrice_le p h₂ h₃) _)
      rw [← ENNReal.pow_le_pow_left_iff (n := 2) two_ne_zero,mul_pow,freePrice,
        ← ENNReal.rpow_two (_ ^ (2 : ℝ)⁻¹),ENNReal.rpow_inv_rpow two_ne_zero,mul_assoc]
      refine (annularWave_sum_sq p h₂ h₃ h k (bandWindow l) hμ).trans ?_
      exact mul_le_mul_right ((sum_le_tsum _).trans (bandEnergy_le h k)) _
    have hx := waveMixed_ae_mem (two_pos.trans_le ha).ne' (ne_top_of_le_ne_top hA hb)
    let v := waveCast r (annularPartial h k l)
    have he : Represents μ v (annularPartial h k l) :=
      hx.mono fun _ ht ↦ spatialValue_ae ht
    have hm : AEStronglyMeasurable v μ :=
      waveCast_meas (eRho0_ne_top p h₂ h₃) (annularPartial_continuous h k l).aestronglyMeasurable
    have hv := represents_eLpNorm he hm a
    have hi : MemLp v a μ := memLp_iff.mpr (hv.trans_lt (hb.trans_lt hA.lt_top))
    refine ⟨hi.toLp _,?_,?_⟩
    · filter_upwards [hi.coeFn_toLp,he] with t ht ht'
      rw [ht]
      exact ht'
    rw [Lp.eNorm_toLp,hv]
    exact hb
  choose w hw hb using windows
  have hc : CauchySeq w := by
    refine EMetric.cauchySeq_iff'.mpr ?_
    intro ε hε
    obtain ⟨l,hl⟩ := (annularPartial_cauchy p h₂ h₃ hh k hε).exists
    refine ⟨l,fun m hm ↦ ?_⟩
    rw [Lp.edist_def,represents_eLpNorm (represents_sub (hw m) (hw l))
      ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))]
    exact (waveMixed_mono hμ _ _ _).trans_lt (hl m hm)
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
  -- The two limits agree as tempered distributions for almost every time.
  have hu : ∀ t, Tendsto (fun l ↦ annularPartial h k l t) atTop (𝓝 (wave t h k)) := by
    intro t
    by_cases ht : 0 ≤ t
    · exact (annularPartial_uniform h k t).tendsto_at (Set.right_mem_Icc.mpr ht)
    exact annularPartial_tendsto h k t
  have he : ∀ᵐ t ∂μ, (v t : 𝓢'(Space 10, ℂ)) = (wave t h k : 𝓢'(Space 10, ℂ)) := by
    obtain ⟨b,hb',hae⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
    have hall : ∀ᵐ t ∂μ, ∀ l, ⇑(w l t) =ᵐ[volume] ⇑(annularPartial h k l t) :=
      ae_all_iff.mpr hw
    filter_upwards [hae,hall] with t ht ht'
    have h₁ := ((Lp.toTemperedDistributionCLM ℂ volume r).continuous.tendsto (v t)).comp ht
    have h₂' := ((Lp.toTemperedDistributionCLM ℂ volume 2).continuous.tendsto
      (wave t h k)).comp ((hu t).comp hb'.tendsto_atTop)
    exact tendsto_nhds_unique_of_eventuallyEq h₁ h₂'
      (.of_forall fun j ↦ Rd.toTemperedDistribution_eq_of_ae_eq (ht' (b j)))
  have hr : Represents μ (⇑v) (fun t ↦ wave t h k) :=
    he.mono fun _ ht ↦ ae_eq_of_distrib_eq ht
  rw [← represents_eLpNorm hr (Lp.aestronglyMeasurable v),← Lp.eNorm_def]
  exact le_of_tendsto hv.eNorm (.of_forall hb)

theorem wave_mixed_finite {h : L2 10} (hh : MemHs 1 h) (k : L2 10)
    {μ : Measure ℝ} (hμ : μ ≤ volume) :
    waveMixed (fun t ↦ wave t h k) (ENNReal.ofReal p) (eRho0 p h₂ h₃) μ ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨gradientNorm_ne_top hh,eNorm_ne_top⟩))
    (wave_mixed_bound p h₂ h₃ h k hμ)

theorem freeStrichartz :
    ∃ C : ℝ, 0 < C ∧ ∀ h k : L2 10, MemHs 1 h →
      waveMixed (fun t ↦ wave t h k) (ENNReal.ofReal p) (eRho0 p h₂ h₃) forwardTime ≤
        ENNReal.ofReal C * (gradientNorm h + ‖k‖ₑ) ∧
      waveMixed (fun t ↦ wave t h k) (ENNReal.ofReal p) (eRho0 p h₂ h₃) forwardTime ≠ ⊤ :=
  ⟨freeCost p h₂ h₃,freeCost_pos p h₂ h₃,fun h k hh ↦
    ⟨wave_mixed_bound p h₂ h₃ h k Measure.restrict_le_self,
      wave_mixed_finite p h₂ h₃ hh k Measure.restrict_le_self⟩⟩

end Strauss.Ten
