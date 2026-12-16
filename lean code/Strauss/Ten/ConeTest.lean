module

public import Strauss.Ten.ConeLimit

/-! A compact spatial test stays outside the expanding ball on a relative time neighborhood. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set
open scoped ContDiff

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {R t T : ℝ} {U : ℝ → L2 n} {φ : Space n → ℝ}

theorem exterior_test_slab (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ {x | R+t < ‖x‖}) :
    ∃ T > t, ∀ r ∈ Icc 0 T, tsupport φ ⊆ {x | R+r < ‖x‖} := by
  by_cases hn : (tsupport φ).Nonempty
  · obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn hn (continuous_norm.continuousOn)
    obtain ⟨b,ht,hb⟩ := exists_between (show R+t < ‖x‖ from hs hx)
    refine ⟨b-R,by linarith,?_⟩
    intro r hr y hy
    have hxy : ‖x‖ ≤ ‖y‖ := hmin hy
    change R+r < ‖y‖
    linarith [hr.2]
  · obtain ⟨T,hT⟩ := exists_gt t
    exact ⟨T,hT,fun _ _ x hx ↦ (hn ⟨x,hx⟩).elim⟩

theorem spatial_test_eq (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (u : L2 n) :
    (∫ x, φ x • u x) = inner ℂ ((complexify (hc.toSchwartzMap hφ)).toLp 2 volume) u := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(complexify (hc.toSchwartzMap hφ)).coeFn_toLp 2] with x hx
  rw [RCLike.inner_apply,hx,complexify_apply,Complex.conj_ofReal,Complex.real_smul,mul_comm]
  rfl

theorem spatial_test_continuous (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hu : ContinuousOn U (Icc 0 T)) :
    ContinuousOn (fun r ↦ ∫ x, φ x • U r x) (Icc 0 T) := by
  simp_rw [spatial_test_eq hφ hc]
  exact continuousOn_const.inner hu

theorem spatial_test_zero {u : L2 n} (hu : InRadius R (⇑u))
    (hs : tsupport φ ⊆ {x | R < ‖x‖}) :
    (∫ x, φ x • u x) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [hu] with x hx
  by_cases h : x ∈ tsupport φ
  · rw [hx (hs h),smul_zero,Pi.zero_apply]
  · rw [image_eq_zero_of_notMem_tsupport h,zero_smul,Pi.zero_apply]

end Strauss.Ten
