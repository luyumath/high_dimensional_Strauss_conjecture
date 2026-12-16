module

public import Strauss.Free.Exterior

/-! The smooth-data support conclusion of Lemma 2.A1 (2). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Metric Filter Topology Set

namespace Strauss.Free
variable {n : ℕ}

theorem coord_zero_outside {h : 𝓢(Space n, ℝ)} {R : ℝ}
    (hh : ∀ x, R < ‖x‖ → h x = 0) {x : Space n} (hx : R < ‖x‖) (i : Fin n) :
    coord i h x = 0 := by
  have he : (⇑h) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact hh y hy
  rw [coord, SchwartzMap.lineDerivOp_apply_eq_fderiv, he.fderiv_eq]
  simp

theorem exterior_initial {h k : 𝓢(Space n, ℝ)} {R : ℝ}
    (hh : ∀ x, R < ‖x‖ → h x = 0) (hk : ∀ x, R < ‖x‖ → k x = 0) :
    exterior h k R 0 = 0 := by
  unfold exterior
  refine setIntegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x hx ↦ ?_)
  have hx' : R < ‖x‖ := by simpa [mem_closedBall] using hx
  simp [energy, density, hk x hx', coord_zero_outside hh hx']

variable [Fact (0 < n)]

theorem exterior_zero {h k : 𝓢(Space n, ℝ)} {R t : ℝ} (hR : 0 < R)
    (hh : ∀ x, R < ‖x‖ → h x = 0) (hk : ∀ x, R < ‖x‖ → k x = 0)
    (ht : 0 ≤ t) : exterior h k R t = 0 := by
  apply le_antisymm _ (exterior_nonneg _ _ _ _)
  exact (exterior_antitone h k hR (show 0 ∈ Strauss.time from le_rfl) ht ht).trans_eq
    (exterior_initial hh hk)

theorem velocity_zero_outside {h k : 𝓢(Space n, ℝ)} {R t : ℝ} (hR : 0 < R)
    (hh : ∀ x, R < ‖x‖ → h x = 0) (hk : ∀ x, R < ‖x‖ → k x = 0)
    (ht : 0 ≤ t) {x : Space n} (hx : R + t < ‖x‖) : realWave t k (Δ h) x = 0 := by
  have hmem : x ∈ (closedBall (0 : Space n) (R + t))ᶜ := by simpa [mem_closedBall] using hx
  have hae : energy h k t =ᵐ[volume.restrict (closedBall (0 : Space n) (R + t))ᶜ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun y ↦ density_nonneg _ _ y)
      (integrable_density _ _).integrableOn).mp (exterior_zero hR hh hk ht)
  have he : density (realWave t h k) (realWave t k (Δ h)) x = 0 :=
    Measure.eqOn_open_of_ae_eq hae isClosed_closedBall.isOpen_compl
      (continuous_density _ _).continuousOn continuous_const.continuousOn hmem
  have hb := density_velocity_le (realWave t h k) (realWave t k (Δ h)) x
  rw [he] at hb
  nlinarith

/-- At a fixed exterior point the velocity is zero along the entire vertical segment. -/
theorem realWave_zero_outside {h k : 𝓢(Space n, ℝ)} {R t : ℝ} (hR : 0 < R)
    (hh : ∀ x, R < ‖x‖ → h x = 0) (hk : ∀ x, R < ‖x‖ → k x = 0)
    (ht : 0 ≤ t) {x : Space n} (hx : R + t < ‖x‖) : realWave t h k x = 0 := by
  have hd (s : ℝ) (_ : s ∈ uIcc 0 t) :
      HasDerivAt (fun r ↦ realWave r h k x) (realWave s k (Δ h) x) s :=
    hasDerivAt_realWave h k x s
  have hc : Continuous (fun s ↦ realWave s k (Δ h) x) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_velocity h k x s).continuousAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 t)
  have hz : EqOn (fun s ↦ realWave s k (Δ h) x) (fun _ ↦ 0) (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    exact fun s hs ↦ velocity_zero_outside hR hh hk hs.1
      (lt_of_le_of_lt (add_le_add_right hs.2 R) hx)
  rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero,
    realWave_zero, hh x (by linarith), sub_zero] at hi
  exact hi.symm

theorem tsupport_realWave {h k : 𝓢(Space n, ℝ)} {R t : ℝ} (hR : 0 < R)
    (hh : ∀ x, R < ‖x‖ → h x = 0) (hk : ∀ x, R < ‖x‖ → k x = 0)
    (ht : 0 ≤ t) : tsupport (⇑(realWave t h k)) ⊆ closedBall 0 (R + t) := by
  apply closure_minimal _ isClosed_closedBall
  refine Function.support_subset_iff'.mpr fun x hx ↦ realWave_zero_outside hR hh hk ht ?_
  simpa [mem_closedBall] using hx

end Strauss.Free
