module

public import Strauss.High.BareBounds
public import Strauss.High.RadialCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Product rules for the cone cutoff and the radial profile. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p a m₀ R b y r s t χ d : ℝ}
variable {x : Space n} {z : ℝ × Space n}
variable {f g : ℝ → ℝ} {w u : ℝ × Space n → ℝ}

theorem forwardD_germ_eq (v : ℝ × Space n)
    (h : w =ᶠ[𝓝[forwardDomain n] z] u) :
    forwardD v w =ᶠ[𝓝[forwardDomain n] z] forwardD v u := by
  filter_upwards [h.fderivWithin (𝕜 := ℝ)] with y hy
  rw [forwardD, forwardD, hy]

theorem forwardWave_germ_eq (hz : z ∈ forwardDomain n) (h : w =ᶠ[𝓝 z] u) :
    forwardWave w z = forwardWave u z := by
  have h₂ (v : ℝ × Space n) :
      forwardD v (forwardD v w) z = forwardD v (forwardD v u) z :=
    (forwardD_germ_eq v (forwardD_germ_eq v (h.filter_mono nhdsWithin_le_nhds))).self_of_nhdsWithin hz
  simp only [forwardWave,h₂]

theorem cut_time_two (hf : ContDiff ℝ 2 f) (hg : ContDiffAt ℝ 2 g t) (r : ℝ) :
    deriv (deriv (fun y => f (y-r)*g y)) t =
      deriv (deriv f) (t-r)*g t + 2*deriv f (t-r)*deriv g t + f (t-r)*deriv (deriv g) t := by
  have h : ContDiffAt ℝ 2 (fun y => f (y-r)) t :=
    hf.contDiffAt.comp (f := fun y => y-r) t (contDiffAt_id.sub contDiffAt_const)
  rw [deriv_two_mul h hg,deriv_two_sub_const,deriv_comp_sub_const]

theorem cut_space_two (hf : ContDiff ℝ 2 f) (hx : x ≠ 0)
    (hg : ContDiffAt ℝ 2 g ‖x‖) (t : ℝ) :
    PDE.laplacian (fun y : Space n => f (t-‖y‖)*g ‖y‖) x =
      deriv (deriv f) (t-‖x‖)*g ‖x‖ + f (t-‖x‖)*PDE.laplacian (fun y => g ‖y‖) x -
      deriv f (t-‖x‖) * (2*deriv g ‖x‖ + ((n:ℝ)-1)/‖x‖ * g ‖x‖) := by
  have h : ContDiffAt ℝ 2 (fun y => f (t-y)) ‖x‖ :=
    hf.contDiffAt.comp (f := fun y => t-y) ‖x‖ (contDiffAt_const.sub contDiffAt_id)
  have hp := laplacian_radial (fun y => f (t-y)*g y) x hx (h.mul hg)
  have hq := laplacian_radial g x hx hg
  simp only [Function.comp_def] at hp hq
  rw [hp,hq,deriv_two_mul h hg,
    deriv_fun_mul (h.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num)),
    deriv_two_const_sub,deriv_comp_const_sub]
  ring

def bareRadial (a R t r : ℝ) : ℝ :=
  t^3 * shiftedPower a ((1+t+R)^2) (r^2)

theorem barePhi_radial (a R t : ℝ) (x : Space n) :
    barePhi a R (t,x) = bareRadial a R t ‖x‖ := by
  exact congrArg (t^3 * ·) (congrFun (barrierF_space_eq a R t) x)

theorem bareRadial_smooth (a : ℝ) (hR : 0 < R) (ht : 0 ≤ t) (r : ℝ) :
    ContDiffAt ℝ 2 (bareRadial a R t) r :=
  contDiffAt_const.mul (squaredPower_smooth a (by positivity))

theorem bareRadial_deriv (a : ℝ) (hR : 0 < R) (ht : 0 ≤ t) (x : Space n) :
    deriv (bareRadial a R t) ‖x‖ =
      t^3 * (-(a+3)*‖x‖/barrierQ R (t,x)*barrierF a R (t,x)) := by
  have hd : 0 < ‖x‖^2 + (1+t+R)^2 := by positivity
  unfold bareRadial
  rw [deriv_const_mul _ ((squaredPower_smooth a hd).differentiableAt (by norm_num)),
    squaredPower_deriv a hd]
  simp only [shiftedPower,barrierF,barrierQ,add_comm (‖x‖^2)]

end Strauss.High.Grid
end
