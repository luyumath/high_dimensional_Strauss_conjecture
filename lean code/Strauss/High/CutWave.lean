module

public import Strauss.High.BarrierProduct
public import Strauss.High.BarrierBracket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Expansion of the wave operator on the cone cutoff, away from the axis. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p a m₀ R b y r s t χ d : ℝ}
variable {x : Space n} {z : ℝ × Space n}

theorem coneCut_laplacian (hbR : b < R) (hx : x ≠ 0) (t : ℝ) :
    PDE.laplacian (fun y => coneCut R b (t,y)) x =
      deriv (deriv (smoothCut (-R) (-b))) (t-‖x‖) -
      2*m n/‖x‖ * deriv (smoothCut (-R) (-b)) (t-‖x‖) := by
  let f := smoothCut (-R) (-b)
  have hc : ContDiff ℝ 2 f := (smoothCut_smooth (neg_lt_neg hbR)).of_le (by simp)
  have hr : ContDiffAt ℝ 2 (fun r => f (t-r)) ‖x‖ :=
    hc.contDiffAt.comp (f := fun y => t-y) ‖x‖ (contDiffAt_const.sub contDiffAt_id)
  change PDE.laplacian ((fun r => f (t-r)) ∘ norm) x = _
  rw [laplacian_radial _ x hx hr, deriv_two_const_sub, deriv_comp_const_sub]
  unfold f m
  ring

theorem coneCut_wave (hb : 0 < b) (hbR : b < R) (ht : 0 ≤ t) (hx : x ≠ 0) :
    forwardWave (coneCut R b) (t,x) =
      2*m n/‖x‖ * deriv (smoothCut (-R) (-b)) (t-‖x‖) := by
  have hc : ∀ z ∈ forwardDomain n, ContDiffAt ℝ 2 (coneCut R b) z :=
    fun _ hz => (coneCut_smooth hb hbR hz).of_le (by simp)
  rw [wave_from_smooth hc ht, coneCut_laplacian hbR hx]
  change deriv (deriv (fun u => smoothCut (-R) (-b) (u-‖x‖))) t - _ = _
  rw [deriv_two_sub_const]
  ring

theorem barrierPhi_at (a : ℝ) (hb : 0 < b) (hbR : b < R) (hz : z ∈ forwardDomain n) :
    ContDiffAt ℝ 2 (barrierPhi a R b) z :=
  ((coneCut_smooth hb hbR hz).of_le (by simp)).mul (barePhi_smooth a (hb.trans hbR) hz)

theorem barrierPhi_space_product (a : ℝ) (hb : 0 < b) (hbR : b < R) (ht : 0 ≤ t)
    (hx : x ≠ 0) :
    PDE.laplacian (fun y => barrierPhi a R b (t,y)) x =
      deriv (deriv (smoothCut (-R) (-b))) (t-‖x‖)*barePhi a R (t,x) +
      coneCut R b (t,x)*PDE.laplacian (fun y => barePhi a R (t,y)) x -
      deriv (smoothCut (-R) (-b)) (t-‖x‖) *
        (2*deriv (bareRadial a R t) ‖x‖ + ((n:ℝ)-1)/‖x‖ * barePhi a R (t,x)) := by
  have hf := (smoothCut_smooth (neg_lt_neg hbR)).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
  have hg := bareRadial_smooth a (hb.trans hbR) ht ‖x‖
  change PDE.laplacian (fun y => coneCut R b (t,y)*barePhi a R (t,y)) x = _
  simp only [barePhi_radial, coneCut]
  exact cut_space_two hf hx hg t

theorem barrierPhi_wave_product (a : ℝ) (hb : 0 < b) (hbR : b < R) (ht : 0 ≤ t)
    (hx : x ≠ 0) :
    forwardWave (barrierPhi a R b) (t,x) =
      coneCut R b (t,x)*forwardWave (barePhi a R) (t,x) +
      deriv (smoothCut (-R) (-b)) (t-‖x‖) *
        (2*(deriv (fun u => barePhi a R (u,x)) t + deriv (bareRadial a R t) ‖x‖) +
          2*m n/‖x‖ * barePhi a R (t,x)) := by
  have hw : ∀ z ∈ forwardDomain n, ContDiffAt ℝ 2 (barePhi a R) z :=
    fun _ hz => barePhi_smooth a (hb.trans hbR) hz
  have hu : ∀ z ∈ forwardDomain n, ContDiffAt ℝ 2 (barrierPhi a R b) z :=
    fun _ hz => barrierPhi_at a hb hbR hz
  have hg : ContDiffAt ℝ 2 (fun u => barePhi a R (u,x)) t :=
    (hw (t,x) ht).comp (f := fun u => (u,x)) t (contDiffAt_id.prodMk contDiffAt_const)
  have hf := (smoothCut_smooth (neg_lt_neg hbR)).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
  rw [wave_from_smooth hu ht, wave_from_smooth hw ht,
    barrierPhi_space_product a hb hbR ht hx]
  change deriv (deriv (fun u => smoothCut (-R) (-b) (u-‖x‖)*barePhi a R (u,x))) t - _ = _
  rw [cut_time_two hf hg]
  simp only [coneCut, m]
  ring

end Strauss.High.Grid
end
