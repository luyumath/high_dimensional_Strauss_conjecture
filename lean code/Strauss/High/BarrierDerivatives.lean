module

public import Strauss.High.BarrierScalar
public import Strauss.High.ForwardSlices
public import Strauss.High.Reuse.SquaredRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Time and space derivatives of the uncut profile, including the spatial origin. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p a m₀ R b y r s t χ d : ℝ}
variable {x : Space n} {z : ℝ × Space n}

theorem barrierF_time_eq (a R : ℝ) (x : Space n) :
    (fun u => barrierF a R (u,x)) =
      (fun u => shiftedPower a (‖x‖^2) ((u+(1+R))^2)) := by
  funext u
  simp only [barrierF, barrierQ, shiftedPower, show u+(1+R) = 1+u+R by ring]

theorem barrierF_time_D (a : ℝ) (hR : 0 < R) (ht : 0 ≤ t) (x : Space n) :
    deriv (fun u => barrierF a R (u,x)) t =
      -(a+3)*(1+t+R)/barrierQ R (t,x) * barrierF a R (t,x) := by
  have hd : 0 < (t+(1+R))^2+‖x‖^2 := by positivity
  rw [barrierF_time_eq, deriv_comp_add_const
    (fun u : ℝ => shiftedPower a (‖x‖^2) (u^2)), squaredPower_deriv a hd,
    show t+(1+R) = 1+t+R by ring]
  rfl

theorem barrierF_time_two (a : ℝ) (hR : 0 < R) (ht : 0 ≤ t) (x : Space n) :
    deriv (deriv (fun u => barrierF a R (u,x))) t =
      (a+3)*barrierF a R (t,x) *
        (-1/barrierQ R (t,x)+(a+5)*(1+t+R)^2/barrierQ R (t,x)^2) := by
  have hd : 0 < (t+(1+R))^2+‖x‖^2 := by positivity
  rw [barrierF_time_eq, deriv_two_add_const
    (fun u : ℝ => shiftedPower a (‖x‖^2) (u^2)), squaredPower_two a hd,
    show t+(1+R) = 1+t+R by ring]
  rfl

theorem barrierF_space_eq (a R t : ℝ) :
    (fun y : Space n => barrierF a R (t,y)) =
      (fun y => shiftedPower a ((1+t+R)^2) (‖y‖^2)) := by
  funext y
  simp only [barrierF, barrierQ, shiftedPower, add_comm (‖y‖^2)]

theorem barrierF_space_D (a : ℝ) (hR : 0 < R) (ht : 0 ≤ t) (x : Space n) (i : Fin n) :
    PDE.partialDeriv i (fun y => barrierF a R (t,y)) x =
      -(a+3)*x i/barrierQ R (t,x) * barrierF a R (t,x) := by
  have hd : 0 < ‖x‖^2+(1+t+R)^2 := by positivity
  have hu : ContDiff ℝ 2 (fun y : Space n => ‖y‖^2) := contDiff_norm_sq ℝ
  rw [barrierF_space_eq, PDE.partialDeriv_comp_real i
    ((shiftedPower_smooth a hd).differentiableAt (by norm_num))
    (hu.differentiable (by norm_num) x), EuclideanLaplacian.partialDeriv_norm_sq,
    shiftedPower_deriv a hd]
  simp only [shiftedPower,barrierF,barrierQ,add_comm (‖x‖^2)]
  ring

theorem barrierF_laplacian (a : ℝ) (hR : 0 < R) (ht : 0 ≤ t) (x : Space n) :
    PDE.laplacian (fun y => barrierF a R (t,y)) x =
      (a+3)*barrierF a R (t,x) *
        (-(n:ℝ)/barrierQ R (t,x) + (a+5)*‖x‖^2/barrierQ R (t,x)^2) := by
  have hd : 0 < ‖x‖^2+(1+t+R)^2 := by positivity
  rw [barrierF_space_eq, laplacian_comp_norm_sq _ x (shiftedPower_smooth a hd),
    shiftedPower_two a hd, shiftedPower_deriv a hd]
  simp only [shiftedPower,barrierF,barrierQ,add_comm (‖x‖^2)]
  ring

end Strauss.High.Grid
end
