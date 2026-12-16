module

public import Strauss.Ten.BandKernel
public import Strauss.Ten.Vendor.TauCompat.Analysis.Distribution.Support
public import Strauss.Ten.Vendor.TauCeti.Analysis.Distribution.TestFunction.Schwartz

/-! Distributional Fourier support in Lemma 5.A1 and reproduction by the scaled kernel. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter Topology TopologicalSpace Distribution Set Metric
open scoped Distributions LineDeriv ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

/-- Localization on compact tests followed by a limit in the Schwartz topology. -/
theorem vanishing_compl_dsupport (u : 𝓢'(Space n, ℂ)) : IsVanishingOn u (dsupport u)ᶜ := by
  let S : 𝓓((⊤ : Opens (Space n)), ℂ) →L[ℂ] ℂ :=
    (u : 𝓢(Space n, ℂ) →L[ℂ] ℂ).comp (TestFunction.toSchwartzMapCLM ℂ)
  have hs : dsupport S ⊆ dsupport u := by
    intro x hx
    by_contra hx'
    obtain ⟨U, hu, ho, hxU⟩ := (notMem_dsupport_iff x).mp hx'
    have hsu : IsVanishingOn S U := fun φ hφ ↦ hu (TestFunction.toSchwartzMapCLM ℂ φ)
      (by simpa only [TestFunction.coe_toSchwartzMapCLM] using hφ)
    exact (Set.disjoint_left.mp (hsu.disjoint_dsupport ho)) hxU hx
  intro φ hφ
  have hz (j : ℕ) : u (Rd.cutoffMul j φ) = 0 := by
    let ψ := (Rd.cutoffMul j φ).toTestFunction (Ω := ⊤)
      (Rd.hasCompactSupport_cutoffMul j φ) (subset_univ _)
    have hj : tsupport ψ ⊆ tsupport φ := by
      simp only [ψ, SchwartzMap.coe_toTestFunction]
      rw [show ⇑(Rd.cutoffMul j φ) = _ from funext (Rd.cutoffMul_apply j φ)]
      exact tsupport_mul_subset_right
    have he : S ψ = 0 := Distribution.isVanishingOn_compl_dsupport S ψ
      (hj.trans (hφ.trans (compl_subset_compl.mpr hs)))
    change u (TestFunction.toSchwartzMapCLM ℂ ψ) = 0 at he
    simpa only [ψ, SchwartzMap.toSchwartzMapCLM_toTestFunction] using he
  have ht : Tendsto (fun j ↦ u (Rd.cutoffMul j φ)) atTop (𝓝 (u φ)) :=
    (u.continuous.tendsto φ).comp (Rd.tendsto_cutoffMul φ)
  simp_rw [hz] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- A closed ball in the paper's frequency variable, pulled back to η. -/
def frequencyBall (n : ℕ) (N : ℝ) : Set (Space n) := {η | ‖xi η‖ ≤ 2 * N}

theorem frequencyBall_eq (n : ℕ) (N : ℝ) :
    frequencyBall n N = closedBall 0 (N / Real.pi) := by
  ext η
  rw [frequencyBall, mem_ofPred_eq, norm_xi, mem_closedBall_zero_iff,
    le_div_iff₀ Real.pi_pos]
  constructor <;> intro h <;> nlinarith

def BandLimited (N : ℝ) (u : 𝓢'(Space n, ℂ)) : Prop :=
  dsupport (𝓕 u : 𝓢'(Space n, ℂ)) ⊆ frequencyBall n N

theorem bandLimited_iff (N : ℝ) (u : 𝓢'(Space n, ℂ)) :
    BandLimited N u ↔ IsVanishingOn (𝓕 u : 𝓢'(Space n, ℂ)) (closedBall 0 (N / Real.pi))ᶜ := by
  rw [BandLimited, frequencyBall_eq]
  refine ⟨fun h ↦ (vanishing_compl_dsupport _).mono (compl_subset_compl.mpr h), ?_⟩
  intro h x hx
  by_contra hx'
  exact Set.disjoint_left.mp (h.disjoint_dsupport isClosed_closedBall.isOpen_compl) hx' hx

variable {N : ℝ}

/-- The unit multiplier is one on a neighbourhood of the closed ball |ξ| ≤ 2,
because |η| ≤ 1/π < 1 there. -/
def bandKernel (hN : 0 < N) : 𝓢(Space n, ℂ) := Rd.schwartzDilate N hN.ne' Rd.lpKernelS

theorem fourier_bandKernel_one (hN : 0 < N) (η : Space n) (h : ‖η‖ ≤ N) :
    (𝓕 (bandKernel hN) : 𝓢(Space n, ℂ)) η = 1 := by
  rw [bandKernel, Rd.fourier_schwartzDilate_apply hN, Rd.fourier_lpKernelS,
    Rd.coe_cutoffSchwartz]
  apply Rd.cutoff_eq_one
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hN).le, inv_mul_le_iff₀ hN, mul_one]
  exact h

theorem tsupport_bandKernel_sub_one (hN : 0 < N) :
    tsupport (⇑(𝓕 (bandKernel hN) : 𝓢(Space n, ℂ)) - 1) ⊆
      (closedBall 0 (N / Real.pi))ᶜ := by
  have hlt : N / Real.pi < N := div_lt_self hN (one_lt_two.trans_le Real.two_le_pi)
  refine (closure_minimal (t := (ball (0 : Space n) N)ᶜ) ?_ isOpen_ball.isClosed_compl).trans
    (compl_subset_compl.mpr (closedBall_subset_ball hlt))
  intro η hη hball
  apply hη
  rw [Pi.sub_apply, Pi.one_apply, fourier_bandKernel_one hN η
    (mem_ball_zero_iff.mp hball).le, sub_self]

theorem band_reproduce (hN : 0 < N) {u : 𝓢'(Space n, ℂ)} (hu : BandLimited N u) :
    TemperedDistribution.fourierMultiplierCLM ℂ (𝓕 (bandKernel hN) : 𝓢(Space n, ℂ)) u = u :=
  TemperedDistribution.fourierMultiplierCLM_eq_self_of_isVanishingOn
    ((bandLimited_iff _ _).mp hu) (𝓕 (bandKernel hN)).hasTemperateGrowth
    (tsupport_bandKernel_sub_one hN)

end Strauss.Ten
