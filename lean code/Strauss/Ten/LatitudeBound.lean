module

public import Strauss.Ten.LatitudeJet
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! The integrable endpoint majorant for the fourth derivative in 5.A7. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Set Filter Topology

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


def endpointWeight (z : ℝ) := (1 - |z|) ^ (-(1/2:ℝ))

theorem latitude_four_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ z ∈ Ioo (-1:ℝ) 1, |iteratedDeriv 4 latitude z| ≤ C * endpointWeight z := by
  let P : Polynomial ℝ := Polynomial.jacobi (-(1/2)) (-(1/2)) 4
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    P.continuous.continuousOn
  refine ⟨384 * |C|, by positivity, ?_⟩
  intro z hz
  have ha : |z| < 1 := abs_lt.mpr hz
  have hpos := sub_pos.mpr ha
  have hle : 1 - |z| ≤ 1-z^2 := by
    rw [← sq_abs]
    exact sub_le_sub_left (pow_le_of_le_one (abs_nonneg _) ha.le two_ne_zero) _
  have he := Real.rpow_le_rpow_of_nonpos hpos hle (by norm_num : -(1/2:ℝ) ≤ 0)
  have hP : |P.eval z| ≤ |C| := by
    rw [← Real.norm_eq_abs]
    exact (hC z (Ioo_subset_Icc_self hz)).trans (le_abs_self _)
  rw [latitude_four hz,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 384),
    abs_of_nonneg (Real.rpow_nonneg (hpos.le.trans hle) _)]
  calc
    _ ≤ 384 * endpointWeight z * |C| := mul_le_mul
      (mul_le_mul_of_nonneg_left he (by norm_num)) hP (abs_nonneg _)
      (mul_nonneg (by norm_num) (Real.rpow_nonneg hpos.le _))
    _ = _ := by ring

theorem intervalIntegrable_endpointWeight :
    IntervalIntegrable endpointWeight volume (-1) 1 := by
  have h : IntervalIntegrable (fun z : ℝ ↦ z ^ (-(1/2:ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hl : IntervalIntegrable (fun z : ℝ ↦ (1+z)^(-(1/2:ℝ))) volume (-1) 0 := by
    simpa only [zero_sub,sub_self] using h.comp_add_left 1
  have hr : IntervalIntegrable (fun z : ℝ ↦ (1-z)^(-(1/2:ℝ))) volume 0 1 := by
    simpa only [sub_zero,sub_self] using h.symm.comp_sub_left 1
  refine IntervalIntegrable.trans (b := 0) (IntervalIntegrable.congr ?_ hl)
    (IntervalIntegrable.congr ?_ hr)
  · rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 0)]
    intro z hz
    simp only [endpointWeight,abs_of_nonpos hz.2,sub_neg_eq_add]
  · rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    intro z hz
    simp only [endpointWeight,abs_of_pos hz.1]

theorem latitude_jet_continuous (j : ℕ) :
    ContinuousOn (iteratedDeriv j latitude) (Ioo (-1) 1) :=
  fun _ hz ↦ (latitude_hasDeriv j hz).continuousAt.continuousWithinAt

theorem latitude_jet_intervalIntegrable {j : ℕ} (hj : j ≤ 4) :
    IntervalIntegrable (iteratedDeriv j latitude) volume (-1) 1 := by
  have hd : (-1:ℝ) ≤ 1 := by norm_num
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hd]
  rcases hj.lt_or_eq with hlt|rfl
  · obtain ⟨g,hg,_,_,he⟩ := latitude_extension hlt
    exact (hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun he measurableSet_Ioo
  · obtain ⟨C,_,hC⟩ := latitude_four_bound
    have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hd).mp
      intervalIntegrable_endpointWeight
    refine (Integrable.const_mul hi C).mono'
      ((latitude_jet_continuous 4).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    rw [Real.norm_eq_abs]
    exact hC z hz


theorem latitude_endpoints {j : ℕ} (hj : j < 4) :
    Tendsto (fun h : ℝ ↦ iteratedDeriv j latitude (-1+h)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h : ℝ ↦ iteratedDeriv j latitude (1-h)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨g,hg,hl,hr,he⟩ := latitude_extension hj
  have h0 : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ha : ∀ᶠ h : ℝ in 𝓝[>] 0, -1+h ∈ Ioo (-1:ℝ) 1 ∧ 1-h ∈ Ioo (-1:ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with h hh
    rcases hh with ⟨hh₀,hh₁⟩
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hL : Tendsto (fun h : ℝ ↦ -1+h) (𝓝[>] 0) (𝓝[Icc (-1) 1] (-1)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using h0.const_add (-1),
      ha.mono fun _ hh ↦ Ioo_subset_Icc_self hh.1⟩
  have hR : Tendsto (fun h : ℝ ↦ 1-h) (𝓝[>] 0) (𝓝[Icc (-1) 1] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using h0.const_sub 1,
      ha.mono fun _ hh ↦ Ioo_subset_Icc_self hh.2⟩
  constructor
  · have ht := ((hg.continuousWithinAt (by norm_num : (-1:ℝ) ∈ Icc (-1) 1)).tendsto.comp hL)
    rw [hl] at ht
    exact ht.congr'
      (ha.mono fun _ hh ↦ he hh.1)
  · have ht := ((hg.continuousWithinAt (by norm_num : (1:ℝ) ∈ Icc (-1) 1)).tendsto.comp hR)
    rw [hr] at ht
    exact ht.congr'
      (ha.mono fun _ hh ↦ he hh.2)

end Strauss.Ten
