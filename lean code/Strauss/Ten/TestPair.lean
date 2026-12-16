module

public import Strauss.Ten.TestSlice

/-! Compact spacetime tests for the two modes of convergence in 5.A9. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal


namespace Strauss.Ten
open Strauss.Free



variable {φ : ℝ × Space 10 → ℂ} (hφ : Continuous φ) (hc : HasCompactSupport φ)

def slabTest (T : ℝ) (u : ℝ → L2 10) : ℂ :=
  ∫ t in Set.Icc 0 T, inner ℂ (testSlice hφ hc 2 t) (u t)

theorem slabTest_eq (T : ℝ) (u : ℝ → L2 10) :
    slabTest hφ hc T u =
      ∫ t in Set.Icc 0 T, ∫ x, u t x * (starRingEnd ℂ) (φ (t,x)) := by
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [testSlice_ae hφ hc 2 t] with x hx
  rw [RCLike.inner_apply,hx]

variable {T : ℝ} {u : ℕ → ℝ → L2 10} {v : ℝ → L2 10}

theorem slabTest_uniform (hu : ∀ m, Continuous (u m)) (hv : Continuous v)
    (h : TendstoUniformlyOn u v atTop (Set.Icc 0 T)) :
    Tendsto (fun m ↦ slabTest hφ hc T (u m)) atTop (𝓝 (slabTest hφ hc T v)) := by
  have hg := testSlice_continuous hφ hc (r := 2) ENNReal.ofNat_ne_top
  unfold slabTest
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ ‖testSlice hφ hc 2 t‖ * (‖v t‖ + 1))
    (.of_forall fun m ↦ (hg.inner (hu m)).aestronglyMeasurable) ?_
    (hg.norm.mul (hv.norm.add continuous_const)).integrableOn_Icc ?_
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp h 1 one_pos] with m hm
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have he := hm t ht
    rw [dist_comm,dist_eq_norm] at he
    have hne := norm_le_norm_add_norm_sub (v t) (u m t)
    linarith [norm_sub_rev (v t) (u m t)]
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact tendsto_const_nhds.inner (h.tendsto_at ht)

theorem slabTest_mixed {a r : ℝ≥0∞} (ha : 1 ≤ a) (hr : 1 < r)
    (hu : ∀ m, Continuous (u m)) (hv : Continuous v)
    (h : Tendsto (fun m ↦ waveMixed (fun t ↦ v t - u m t) a r
        (volume.restrict (Set.Icc 0 T))) atTop (𝓝 0)) :
    Tendsto (fun m ↦ slabTest hφ hc T (u m)) atTop (𝓝 (slabTest hφ hc T v)) := by
  have hg := testSlice_continuous hφ hc (r := 2) ENNReal.ofNat_ne_top
  have ht : a.HolderConjugate a.conjExponent := .conjExponent ha
  have hx : r.HolderConjugate r.conjExponent := .conjExponent hr.le
  have : Fact (1 ≤ r.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ r⟩
  have hfin := testSlice_mixed hφ hc a.conjExponent
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt r.conjExponent r).mpr hr).ne
  have hlim := ENNReal.Tendsto.const_mul h (Or.inr hfin)
  rw [mul_zero] at hlim
  refine tendsto_iff_eNorm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
      (fun m ↦ ?_))
  rw [eNorm_sub_rev,slabTest,slabTest,
    ← integral_sub (hg.inner (𝕜 := ℂ) hv).integrableOn_Icc
      (hg.inner (𝕜 := ℂ) (hu m)).integrableOn_Icc]
  simp_rw [← inner_sub_right]
  refine (integral_pair_mixed (a := a.conjExponent) (b := a) (r := r.conjExponent) (q := r)
    hg.aestronglyMeasurable (hv.sub (hu m)).aestronglyMeasurable).trans ?_
  exact mul_le_mul_left (waveMixed_mono Measure.restrict_le_self _ _ _) _


theorem slabTest_partial (h k : L2 10) (T : ℝ) :
    Tendsto (fun m ↦ slabTest hφ hc T (annularPartial h k m)) atTop
      (𝓝 (slabTest hφ hc T (fun t ↦ wave t h k))) :=
  slabTest_uniform hφ hc (annularPartial_continuous h k)
    (continuous_wave_L2 h k) (annularPartial_uniform h k T)

theorem slabTest_limits (h k : L2 10) (hv : Continuous v)
    {a r : ℝ≥0∞} (ha : 1 ≤ a) (hr : 1 < r)
    (hm : Tendsto (fun m ↦ waveMixed (fun t ↦ v t - annularPartial h k m t) a r
      (volume.restrict (Set.Icc 0 T))) atTop (𝓝 0)) :
    slabTest hφ hc T v = slabTest hφ hc T (fun t ↦ wave t h k) :=
  tendsto_nhds_unique (slabTest_mixed hφ hc ha hr (annularPartial_continuous h k) hv hm)
    (slabTest_partial hφ hc h k T)

theorem slabTest_partial_mixed (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)
    {h : L2 10} (hh : MemHs 1 h) (k : L2 10) (T : ℝ) :
    Tendsto (fun m ↦ slabTest hφ hc T (annularPartial h k m)) atTop
      (𝓝 (slabTest hφ hc T (fun t ↦ wave t h k))) :=
  slabTest_mixed hφ hc (ENNReal.one_lt_two.le.trans (time_two_le p h₂))
    (ENNReal.one_lt_two.trans (eRho0_gt p h₂ h₃)) (annularPartial_continuous h k)
    (continuous_wave_L2 h k) (wave_mixed_tendsto p h₂ h₃ hh k Measure.restrict_le_self)

end Strauss.Ten
