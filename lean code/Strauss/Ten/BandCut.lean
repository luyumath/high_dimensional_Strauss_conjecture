module

public import Strauss.Ten.UnitSymbol

/-! A single radial cutoff for the homogeneous annuli of 5.A8 and 5.A9. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Metric Set Filter Topology

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


/-- The plateau in squared radius is [1/5,29/5] and contains [1/4,4] in its interior. -/
def annularBump : ContDiffBump (3 : ℝ) := ⟨14/5,29/10,by norm_num,by norm_num⟩

def bandCut (ξ : Space 10) := annularBump (‖ξ‖^2)

theorem bandCut_valid : IsWaveCut bandCut where
  smooth := annularBump.contDiff.comp (contDiff_norm_sq ℝ)
  radial := (Function.isRadial_def _).mpr fun {_ _} h ↦ by rw [bandCut,bandCut,h]
  supp := by
    intro ξ hξ
    have h : ‖ξ‖^2 ∈ tsupport (⇑annularBump) :=
      tsupport_comp_subset_preimage (⇑annularBump)
        (show Continuous (fun ξ : Space 10 ↦ ‖ξ‖^2) by fun_prop) hξ
    rw [annularBump.tsupport_eq,mem_closedBall,Real.dist_eq,abs_le] at h
    change - (29/10 : ℝ) ≤ ‖ξ‖ ^ 2 - 3 ∧ ‖ξ‖ ^ 2 - 3 ≤ 29/10 at h
    constructor
    · by_contra! hf
      nlinarith [norm_nonneg ξ]
    · nlinarith [norm_nonneg ξ]

theorem bandCut_plateau {ξ : Space 10} (h : ‖ξ‖^2 ∈ Ioo (1/5:ℝ) (29/5)) :
    bandCut ξ = 1 := by
  apply annularBump.one_of_mem_closedBall
  rw [mem_closedBall,Real.dist_eq,abs_le]
  change -(14/5:ℝ) ≤ ‖ξ‖^2 - 3 ∧ ‖ξ‖^2 - 3 ≤ 14/5
  constructor <;> linarith [h.1,h.2]

theorem bandCut_near {ξ : Space 10} (hl : 1/2 ≤ ‖ξ‖) (hr : ‖ξ‖ ≤ 2) :
    bandCut =ᶠ[𝓝 ξ] 1 := by
  have h : ‖ξ‖^2 ∈ Ioo (1/5:ℝ) (29/5) := by
    constructor <;> nlinarith [norm_nonneg ξ]
  exact (((show Continuous (fun ξ : Space 10 ↦ ‖ξ‖^2) by fun_prop).tendsto ξ).eventually
    (isOpen_Ioo.eventually_mem h)).mono fun _ hy ↦ bandCut_plateau hy

theorem bandCut_one {ξ : Space 10} (hl : 1/2 ≤ ‖ξ‖) (hr : ‖ξ‖ ≤ 2) :
    bandCut ξ = 1 := (bandCut_near hl hr).eq_of_nhds

end Strauss.Ten
