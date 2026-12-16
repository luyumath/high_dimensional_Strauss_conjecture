module

public import Strauss.High.JetProfiles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass the derivatives to the smooth kernel. Only continuity of G is used here. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {t r R b p : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {G : Space n → ℝ}
variable {ρ : Space n → ℝ} {j : ℕ} {T : ℝ}

open scoped Convolution

theorem jetConv_smooth (hρ : ContDiff ℝ ∞ ρ) (hs : ∀ y, 1 ≤ ‖y‖ → ρ y = 0)
    (j : ℕ) (hG : Continuous G) (hz : 0 < z.1) :
    ContDiffAt ℝ ∞ (jetConv ρ j G) z := by
  let T := z.1 + 1
  have hp : z ∈ Ioo (0:ℝ) T ×ˢ (univ : Set (Space n)) :=
    ⟨⟨hz, lt_add_one _⟩, mem_univ _⟩
  have hc := contDiffOn_convolution_left_with_param
    (𝕜 := ℝ) (n := ⊤) (g := fun t y => jetKernel ρ j (t,y))
    (ContinuousLinearMap.mul ℝ ℝ) isOpen_Ioo
    (isCompact_closedBall (0 : Space n) T) (fun _ _ ht hy => jetKernel_outside hs j ht hy)
    (hG.locallyIntegrable (μ := volume)) (jetKernel_strip hρ j T)
  exact hc.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)

theorem jetConv_diff (hρ : ContDiff ℝ ∞ ρ) (hs : ∀ y, 1 ≤ ‖y‖ → ρ y = 0)
    (j : ℕ) (hG : Continuous G) (hz : 0 < z.1) (v : ℝ × Space n) :
    fderiv ℝ (jetConv ρ j G) z v = jetConv (jetNext ρ j v) (j+1) G z := by
  let T := z.1 + 1
  have ht : z.1 ∈ Ioo (0:ℝ) T := ⟨hz, lt_add_one _⟩
  have hd := fderiv_convolution_left_with_param_apply (p := z)
    (ContinuousLinearMap.mul ℝ ℝ) isOpen_Ioo (isCompact_closedBall (0 : Space n) T)
    ((jetKernel_strip hρ j T).of_le (by simp))
    (fun _ h _ hy => jetKernel_outside hs j h hy) (hG.locallyIntegrable (μ := volume)) ht v
  have he : (fun y => fderiv ℝ (jetKernel ρ j) (z.1,y) v) =
      (fun y => jetKernel (jetNext ρ j v) (j+1) (z.1,y)) :=
    funext fun y => jetKernel_diff hρ j (z := (z.1,y)) hz v
  rw [he] at hd
  exact hd

theorem jetAverage_germ (G : Space n → ℝ) (hz : 0 < z.1) :
    jetAverage G =ᶠ[𝓝 z] jetConv jetRho 0 G := by
  filter_upwards [continuous_fst.continuousAt.eventually (Ioi_mem_nhds hz)] with a ha
  exact (jetConv_average G ha a.2).symm

theorem jetAverage_smooth (hG : Continuous G) (hz : 0 < z.1) :
    ContDiffAt ℝ ∞ (jetAverage G) z :=
  (jetConv_smooth (jetRho_smooth n) (fun _ h => jetRho_zero (by linarith)) 0 hG hz
    ).congr_of_eventuallyEq (jetAverage_germ G hz)

theorem jetAverage_diff (hG : Continuous G) (hz : 0 < z.1) (v : ℝ × Space n) :
    fderiv ℝ (jetAverage G) z v = jetConv (jetNext jetRho 0 v) 1 G z := by
  rw [(jetAverage_germ G hz).fderiv_eq]
  exact jetConv_diff (jetRho_smooth n) (fun _ h => jetRho_zero (by linarith)) 0 hG hz v

theorem jetAverage_second (hG : Continuous G) (hz : 0 < z.1) (v w : ℝ × Space n) :
    fderiv ℝ (fun a => fderiv ℝ (jetAverage G) a v) z w =
      jetConv (jetNext (jetNext jetRho 0 v) 1 w) 2 G z := by
  have he : (fun a => fderiv ℝ (jetAverage G) a v) =ᶠ[𝓝 z]
      jetConv (jetNext jetRho 0 v) 1 G := by
    filter_upwards [continuous_fst.continuousAt.eventually (Ioi_mem_nhds hz)] with a ha
    exact jetAverage_diff hG ha v
  rw [he.fderiv_eq]
  exact jetConv_diff (jetNext_smooth (jetRho_smooth n) 0 v)
    (fun y h => jetNext_outside (fun _ hy => jetRho_zero hy.le) 0 v y (by linarith)) 1 hG hz w

end Strauss.High.Grid
end
