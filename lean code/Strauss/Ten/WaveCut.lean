module

public import Strauss.Ten.OscParts
public import Mathlib.Analysis.Normed.Group.RadialFunction

/-! A real radial cutoff supported in the open unit frequency annulus of 5.A7. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set Metric Filter Topology

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


/-- All three hypotheses on the unit frequency cutoff in 5.A7. -/
structure IsWaveCut (χ : Space 10 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  radial : Function.IsRadial χ
  supp : tsupport χ ⊆ {ξ | 1/4 < ‖ξ‖ ∧ ‖ξ‖ < 4}

variable {χ : Space 10 → ℝ}

theorem IsWaveCut.compact (hc : IsWaveCut χ) : HasCompactSupport χ := by
  apply (isCompact_closedBall (0 : Space 10) 4).of_isClosed_subset (isClosed_tsupport _)
  intro ξ hξ
  rw [mem_closedBall,dist_zero_right]
  exact (hc.supp hξ).2.le

theorem IsWaveCut.zero (hc : IsWaveCut χ) {ξ : Space 10} (hξ : ‖ξ‖ ∉ Ioo (1/4:ℝ) 4) :
    χ ξ = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h ↦ hξ (hc.supp h))

def pole : Space 10 := EuclideanSpace.single 0 1

theorem norm_pole : ‖pole‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 10)).norm_eq_one 0

def waveProfile (χ : Space 10 → ℝ) (r : ℝ) := χ (r • pole)

theorem IsWaveCut.profile (hc : IsWaveCut χ) (r : ℝ) (θ : Directions 10) :
    χ (r • (θ : Space 10)) = waveProfile χ r := by
  apply (Function.isRadial_def _).mp hc.radial
  rw [norm_smul,norm_smul,mem_sphere_zero_iff_norm.mp θ.property,norm_pole]

theorem IsWaveCut.profile_zero (hc : IsWaveCut χ) {r : ℝ} (hr : 0 ≤ r)
    (hout : r ∉ Ioo (1/4:ℝ) 4) : waveProfile χ r = 0 := by
  apply hc.zero
  rwa [norm_smul,norm_pole,mul_one,Real.norm_eq_abs,abs_of_nonneg hr]

/-- The radial Jacobian times the squared cutoff. -/
def waveAmp (χ : Space 10 → ℝ) (r : ℝ) := r ^ 9 * waveProfile χ r ^ 2

theorem IsWaveCut.amp_smooth (hc : IsWaveCut χ) : ContDiff ℝ ∞ (waveAmp χ) :=
  (contDiff_id.pow 9).mul ((hc.smooth.comp (contDiff_id.smul contDiff_const)).pow 2)

theorem IsWaveCut.amp_zero_nhds (hc : IsWaveCut χ) {r : ℝ} (hr : 0 ≤ r)
    (hout : r ∉ Ioo (1/4:ℝ) 4) : waveAmp χ =ᶠ[𝓝 r] 0 := by
  have h : r • pole ∉ tsupport χ := by
    intro h
    have hn : ‖r • pole‖ ∈ Ioo (1/4:ℝ) 4 := hc.supp h
    rw [norm_smul,norm_pole,mul_one,Real.norm_eq_abs,abs_of_nonneg hr] at hn
    exact hout hn
  have hu : Continuous (fun t : ℝ ↦ t • pole) := continuous_id'.smul continuous_const
  filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto (hu.tendsto r)] with t ht
  change waveProfile χ t = 0 at ht
  simp [waveAmp,ht]

theorem IsWaveCut.amp_endpoints (hc : IsWaveCut χ) (j : ℕ) :
    iteratedDeriv j (waveAmp χ) (1/4) = 0 ∧ iteratedDeriv j (waveAmp χ) 4 = 0 := by
  constructor
  · rw [(hc.amp_zero_nhds (by norm_num : (0:ℝ) ≤ 1/4) (by simp)).iteratedDeriv_eq j,
      iteratedDeriv_const_zero]
  · rw [(hc.amp_zero_nhds (by norm_num : (0:ℝ) ≤ 4) (by simp)).iteratedDeriv_eq j,
      iteratedDeriv_const_zero]

end Strauss.Ten
