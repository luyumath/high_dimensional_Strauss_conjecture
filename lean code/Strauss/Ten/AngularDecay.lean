module

public import Strauss.Ten.Trim

/-! The angular branch of the fourfold integration by parts in 5.A7. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Set Filter Topology

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


theorem angular_trim {h k : ℝ} (hh : h ∈ Ioo (0:ℝ) 1) (hk : k ≠ 0) :
    oscIntegral k (-1+h) (1-h) (angularJet 0) =
      (∑ j ∈ Finset.range 4, oscBoundary k (-1+h) (1-h) angularJet j) +
      (Complex.I / k) ^ 4 * oscIntegral k (-1+h) (1-h) (angularJet 4) := by
  obtain ⟨hl,hr,hab,hsub⟩ := trim_mem hh
  exact osc_four hab hk
    (fun j _ ↦ (latitude_jet_continuous j).mono hsub)
    (fun j _ _ hz ↦ latitude_hasDeriv j (hsub (Ioo_subset_Icc_self hz)))
    ((latitude_jet_intervalIntegrable le_rfl).mono_set (uIcc_subset_uIcc hl hr))

theorem angular_four {k : ℝ} (hk : k ≠ 0) :
    oscIntegral k (-1) 1 latitude =
      (Complex.I / k) ^ 4 * oscIntegral k (-1) 1 (angularJet 4) := by
  have h := (tendsto_trim_sum k).add
    ((tendsto_trim_osc k le_rfl).const_mul ((Complex.I / k) ^ 4))
  rw [zero_add] at h
  have he : angularJet 0 = latitude := iteratedDeriv_zero
  rw [← he]
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_trim_osc k (Nat.zero_le _)) h ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with t ht
  exact angular_trim ht hk

def angularCost := (surface 9).real univ * ∫ z in (-1:ℝ)..1, |angularJet 4 z|

theorem angularCost_nonneg : 0 ≤ angularCost :=
  mul_nonneg measureReal_nonneg (intervalIntegral.integral_nonneg (by norm_num)
    (fun _ _ ↦ abs_nonneg _))

theorem sphere_oscillation_le (x : Space 10) {r : ℝ} (h : 0 < r * ‖x‖) :
    ‖∫ ω : Directions 10, oscillation r ⟪x,(ω : Space 10)⟫ ∂surface 10‖ ≤
      angularCost * ((r * ‖x‖)^4)⁻¹ := by
  rw [sphere_oscillation,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg measureReal_nonneg]
  have he := osc_four_le (by norm_num) (angular_four h.ne')
  rw [abs_of_pos h] at he
  exact (mul_le_mul_of_nonneg_left he measureReal_nonneg).trans_eq (by unfold angularCost; ring)

theorem sphere_oscillation_large {v r : ℝ} (hv : 1 < |v|) (hr : 1/4 ≤ r)
    (x : Space 10) (hx : |v|/2 < ‖x‖) :
    ‖∫ ω : Directions 10, oscillation r ⟪x,(ω : Space 10)⟫ ∂surface 10‖ ≤
      (8^4 * angularCost) * (|v|^4)⁻¹ := by
  have hv' := zero_lt_one.trans hv
  have hl : |v|/8 ≤ r * ‖x‖ := calc
    _ = (1/4) * (|v|/2) := by ring
    _ ≤ _ := mul_le_mul hr hx.le (by positivity) (by linarith)
  have hk := lt_of_lt_of_le (by positivity : 0 < |v|/8) hl
  refine (sphere_oscillation_le x hk).trans ?_
  calc
    _ ≤ angularCost * ((|v|/8)^4)⁻¹ :=
      mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by positivity) (by positivity)).mpr
        (pow_le_pow_left₀ (by positivity) hl 4)) angularCost_nonneg
    _ = _ := by rw [div_pow,inv_div,div_eq_mul_inv]; ring

end Strauss.Ten
