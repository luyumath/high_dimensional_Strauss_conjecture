module

public import Strauss.High.JetConvolution
public import PDE.Analysis.Integration.CompactByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cancellation of the first and second differentiated kernels. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {t r R b p : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {G : Space n → ℝ}
variable {ρ : Space n → ℝ} {j : ℕ} {T : ℝ}

theorem jetProfile_compact (hs : ∀ y, 1/2 < ‖y‖ → ρ y = 0) :
    HasCompactSupport ρ := by
  apply (isCompact_closedBall (0 : Space n) (1/2)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  rw [mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun h => hy (hs y h)

theorem jetNext_spatial_zero (hρ : ContDiff ℝ ∞ ρ) (hs : ∀ y, 1/2 < ‖y‖ → ρ y = 0)
    (j : ℕ) (v : Space n) : (∫ y, jetNext ρ j (0,v) y) = 0 := by
  have h := PDE.Analysis.integral_mul_fderiv_eq_neg (μ := volume)
    (g := fun _ : Space n => (1 : ℝ)) v (hρ.of_le (by simp)) contDiff_const
    (jetProfile_compact hs)
  simpa [jetNext, eq_comm] using h

theorem jetConv_one (ρ : Space n → ℝ) (j : ℕ) (ht : 0 < t) (x : Space n) :
    jetConv ρ j (fun _ => 1) (t,x) = (t⁻¹)^j * ∫ y, ρ y := by
  rw [jetConv_rescale _ _ _ ht]
  simp

theorem jetNext_mean_zero (hρ : ContDiff ℝ ∞ ρ) (hs : ∀ y, 1/2 < ‖y‖ → ρ y = 0)
    (hm : j = 0 ∨ (∫ y, ρ y) = 0) (v : ℝ × Space n) :
    (∫ y, jetNext ρ j v y) = 0 := by
  by_cases hv : v.1 = 0
  · rw [show v = (0,v.2) by exact Prod.ext hv rfl]
    exact jetNext_spatial_zero hρ hs j _
  let z : ℝ × Space n := (1,0)
  have hz : 0 < z.1 := zero_lt_one
  have he : jetConv ρ j (fun _ => 1) =ᶠ[𝓝 z] fun _ => ∫ y, ρ y := by
    filter_upwards [continuous_fst.continuousAt.eventually (Ioi_mem_nhds hz)] with a ha
    change 0 < a.1 at ha
    rw [show jetConv ρ j (fun _ => 1) a = _ from jetConv_one ρ j ha a.2]
    rcases hm with h | h <;> simp [h]
  have hd := jetConv_diff hρ (fun _ h => hs _ (by linarith)) j
    (continuous_const (y := (1:ℝ))) hz v
  rw [(hasFDerivAt_zero_of_eventually_const _ he).fderiv] at hd
  have hs1 := jetConv_one (jetNext ρ j v) (j+1) zero_lt_one (0 : Space n)
  exact (by simpa [z] using (hd.trans hs1).symm)

theorem jetNext_first_zero (v : ℝ × Space n) :
    (∫ y, jetNext jetRho 0 v y) = 0 :=
  jetNext_mean_zero (jetRho_smooth n) (fun _ h => jetRho_zero h.le) (Or.inl rfl) v

theorem jetNext_second_zero (v w : ℝ × Space n) :
    (∫ y, jetNext (jetNext jetRho 0 v) 1 w y) = 0 :=
  jetNext_mean_zero (jetNext_smooth (jetRho_smooth n) _ _)
    (jetNext_outside (fun _ h => jetRho_zero h.le) 0 v) (.inr (jetNext_first_zero v)) w

end Strauss.High.Grid
end
