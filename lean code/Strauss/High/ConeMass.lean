module

public import Strauss.High.Contract
public import Strauss.High.Residual
public import Strauss.High.Reuse.MeshVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Mass of a nonnegative residual in a forward cone and its exponentially weighted tail. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric

namespace Strauss.High.Grid

variable {n : ℕ} {R D t : ℝ} {u : ℝ × Space n → ℝ}

theorem total_cone_bound (hR : 0 < R) (ht : 0 ≤ t)
    (hout : ∀ x, t+R < ‖x‖ → u (t,x) = 0)
    (hb : ∀ x, u (t,x) ∈ Icc (0:ℝ) D) :
    total u t ∈ Icc 0 (D*((t+R)^n*volume.real (ball (0:Space n) 1))) := by
  refine ⟨integral_nonneg (fun x => (hb x).1),?_⟩
  have hzero : ∀ x ∉ closedBall (0:Space n) (t+R), u (t,x) = 0 := by
    intro x hx
    exact hout x (lt_of_not_ge fun h => hx (mem_closedBall.mpr ((dist_zero_right x).trans_le h)))
  unfold total
  rw [← ball_volume (by positivity : 0 < t+R) (0:Space n),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun x => u (t,x)) hzero]
  refine (Real.le_norm_self _).trans
    (norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top ?_)
  intro x _
  rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
  exact (hb x).2

theorem shifted_volume_limit (n : ℕ) (R D : ℝ) :
    Tendsto (weighted (fun t => D*(t+R)^n)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_atTop_add_const_right atTop R tendsto_id)).mul_const (Real.exp R * D)
  rw [zero_mul] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  change (t+R)^n * Real.exp (-(t+R)) * (Real.exp R * D) =
    Real.exp (-t) * (D*(t+R)^n)
  rw [← show -(t+R)+R = -t by ring, Real.exp_add]
  ring

theorem uniform_cone_mass (n : ℕ) (hR : 0 < R) (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : ℝ × Space n → ℝ) (s : ℝ), 0 ≤ s →
      (∀ t ≥ 0, ∀ x, t+R < ‖x‖ → u (t,x) = 0) →
      (∀ t ≥ 0, ∀ x, u (t,x) ∈ Icc (0:ℝ) (D*s)) →
      maxMass (total u) ≤ K*s ∧ Tendsto (weighted (total u)) atTop (𝓝 0) := by
  let d := D*volume.real (ball (0:Space n) 1)
  let F := fun t : ℝ => d*(t+R)^n
  have hF : Continuous F := continuous_const.mul ((continuous_id.add continuous_const).pow n)
  have hlim : Tendsto (weighted F) atTop (𝓝 0) := shifted_volume_limit n R d
  obtain ⟨K,hK⟩ := mass_bdd hF.continuousOn hlim
  refine ⟨max K 0, le_max_right _ _, ?_⟩
  intro u s hs hout hb
  have h (t : ℝ) (ht : 0 ≤ t) :
      0 ≤ weighted (total u) t ∧ weighted (total u) t ≤ weighted F t * s := by
    have hu := total_cone_bound hR ht (hout t ht) (hb t ht)
    refine ⟨mul_nonneg (Real.exp_pos _).le hu.1, ?_⟩
    refine (mul_le_mul_of_nonneg_left hu.2 (Real.exp_pos (-t)).le).trans_eq ?_
    unfold weighted F d
    ring
  constructor
  · refine csSup_le ⟨_, mem_image_of_mem _ (show (0:ℝ) ∈ time from le_rfl)⟩ ?_
    rintro _ ⟨t,ht,rfl⟩
    exact (h t ht).2.trans (mul_le_mul_of_nonneg_right
      ((hK (mem_image_of_mem _ ht)).trans (le_max_left _ _)) hs)
  · have he := hlim.mul_const s
    rw [zero_mul] at he
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      ((eventually_ge_atTop (0:ℝ)).mono fun t ht => (h t ht).1)
      ((eventually_ge_atTop (0:ℝ)).mono fun t ht => (h t ht).2)

end Strauss.High.Grid
end
