module

public import Strauss.High.WaveCut

/-! The spatial derivatives vanish up to the boundary of the inner ball, and outside the cutoff support. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {κ R : ℝ} {x : Space n}

theorem cutError_inner (hκ : 0 < κ) (hR : 0 < R) (g : Space n → ℝ) (hx : ‖x‖ ≤ κ*R) :
    cutError (spaceCut hκ R) g x = 0 := by
  have hm : x ∈ closure (Metric.ball (0 : Space n) (κ*R)) := by
    rw [closure_ball _ (mul_pos hκ hR).ne', Metric.mem_closedBall, dist_zero_right]
    exact hx
  have he : EqOn (spaceCut hκ R) (fun _ => (1 : ℝ)) (Metric.ball (0 : Space n) (κ*R)) := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    exact spaceCut_one hκ hR hy.le
  have hs : ContDiff ℝ 2 (spaceCut (n := n) hκ R) :=
    (spaceCut_smooth hκ R).of_le (by norm_num)
  have h₁ (j : Fin n) : PDE.partialDeriv j (spaceCut hκ R) x = 0 := by
    have h := PDE.partialDeriv_eq_on_closure_of_eqOn_open j Metric.isOpen_ball
      (hs.of_le (by norm_num)) contDiff_const he hm
    simpa only [PDE.partialDeriv, fderiv_const_apply, zero_apply] using h
  have h₂ : PDE.laplacian (spaceCut hκ R) x = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have h := PDE.secondPartialDeriv_eq_on_closure_of_eqOn_open j j Metric.isOpen_ball
      hs contDiff_const he hm
    simpa only [PDE.partialDeriv, fderiv_const_apply, zero_apply] using h
  simp [cutError, h₁, h₂]

theorem cutError_outer (hκ : 0 < κ) (hR : 0 < R) (g : Space n → ℝ) (hx : 2*κ*R ≤ ‖x‖) :
    spaceCut hκ R x = 0 ∧ cutError (spaceCut hκ R) g x = 0 := by
  have ho : x ∉ tsupport (spaceCut hκ R) := by
    intro hh
    have hy := spaceCut_tsupport hκ hR hh
    rw [Metric.mem_ball, dist_zero_right] at hy
    exact hx.not_gt hy
  refine ⟨image_eq_zero_of_notMem_tsupport ho, ?_⟩
  rw [cutError, EuclideanLaplacian.laplacian_eq_zero_of_notMem_tsupport ho]
  simp [PDE.partialDeriv, fderiv_of_notMem_tsupport ℝ ho]

end Strauss.High.Grid
end
