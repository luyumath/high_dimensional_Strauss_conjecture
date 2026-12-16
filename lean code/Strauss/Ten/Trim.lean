module

public import Strauss.Ten.OscParts
public import Strauss.Ten.LatitudeBound

/-! Convergence on the symmetrically truncated latitude interval in 5.A7. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Set Topology

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


theorem trim_mem {h : ℝ} (hh : h ∈ Ioo (0:ℝ) 1) :
    -1+h ∈ uIcc (-1:ℝ) 1 ∧ 1-h ∈ uIcc (-1:ℝ) 1 ∧ -1+h ≤ 1-h ∧
      Icc (-1+h) (1-h) ⊆ Ioo (-1:ℝ) 1 := by
  rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  rcases hh with ⟨h₀,h₁⟩
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,
    Icc_subset_Ioo (by linarith) (by linarith)⟩

theorem trim_tendsto :
    Tendsto (fun h : ℝ ↦ -1+h) (𝓝[>] 0) (𝓝 (-1)) ∧
    Tendsto (fun h : ℝ ↦ 1-h) (𝓝[>] 0) (𝓝 1) := by
  have h0 : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  exact ⟨by simpa using h0.const_add (-1),by simpa using h0.const_sub 1⟩

theorem tendsto_trim_integral {F : ℝ → ℂ} (hF : IntervalIntegrable F volume (-1) 1) :
    Tendsto (fun h : ℝ ↦ ∫ t in (-1+h)..(1-h), F t) (𝓝[>] 0)
      (𝓝 (∫ t in (-1:ℝ)..1, F t)) := by
  have he := Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)
  have hp := intervalIntegral.continuousOn_primitive_interval' hF left_mem_uIcc
  have ha : Tendsto (fun h : ℝ ↦ -1+h) (𝓝[>] 0) (𝓝[uIcc (-1:ℝ) 1] (-1)) :=
    tendsto_nhdsWithin_iff.mpr ⟨trim_tendsto.1,Eventually.mono he fun _ hh ↦ (trim_mem hh).1⟩
  have hb : Tendsto (fun h : ℝ ↦ 1-h) (𝓝[>] 0) (𝓝[uIcc (-1:ℝ) 1] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨trim_tendsto.2,Eventually.mono he fun _ hh ↦ (trim_mem hh).2.1⟩
  have ht := ((hp.continuousWithinAt right_mem_uIcc).tendsto.comp hb).sub
    ((hp.continuousWithinAt left_mem_uIcc).tendsto.comp ha)
  simp only [Function.comp_def,intervalIntegral.integral_same,sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [he] with h hh
  obtain ⟨hl,hr,_⟩ := trim_mem hh
  exact intervalIntegral.integral_interval_sub_left
    (hF.mono_set (uIcc_subset_uIcc left_mem_uIcc hr))
    (hF.mono_set (uIcc_subset_uIcc left_mem_uIcc hl))

def angularJet (j : ℕ) := iteratedDeriv j latitude

theorem tendsto_trim_osc (k : ℝ) {j : ℕ} (hj : j ≤ 4) :
    Tendsto (fun h : ℝ ↦ oscIntegral k (-1+h) (1-h) (angularJet j)) (𝓝[>] 0)
      (𝓝 (oscIntegral k (-1) 1 (angularJet j))) :=
  tendsto_trim_integral (intervalIntegrable_oscillation k (latitude_jet_intervalIntegrable hj))

theorem tendsto_trim_boundary (k : ℝ) {j : ℕ} (hj : j < 4) :
    Tendsto (fun h : ℝ ↦ oscBoundary k (-1+h) (1-h) angularJet j) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hl,hr⟩ := latitude_endpoints hj
  have h₁ := (((continuous_oscillation k).tendsto _).comp trim_tendsto.1).mul
    ((Complex.continuous_ofReal.tendsto _).comp hl)
  have h₂ := (((continuous_oscillation k).tendsto _).comp trim_tendsto.2).mul
    ((Complex.continuous_ofReal.tendsto _).comp hr)
  simpa only [oscBoundary,angularJet,Function.comp_def,Complex.ofReal_zero,mul_zero,sub_zero]
    using (h₁.sub h₂).const_mul ((Complex.I / k) ^ (j+1))

theorem tendsto_trim_sum (k : ℝ) :
    Tendsto (fun h : ℝ ↦ ∑ j ∈ Finset.range 4, oscBoundary k (-1+h) (1-h) angularJet j)
      (𝓝[>] 0) (𝓝 0) := by
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum (f := fun j h ↦ oscBoundary k (-1+h) (1-h) angularJet j)
      (a := fun _ ↦ (0:ℂ)) (Finset.range 4)
      (fun _ hj ↦ tendsto_trim_boundary k (Finset.mem_range.mp hj))

end Strauss.Ten
