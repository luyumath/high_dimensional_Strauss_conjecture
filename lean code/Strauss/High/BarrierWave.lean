module

public import Strauss.High.BarrierDerivatives
public import Strauss.High.BarrierQuadratic
public import Strauss.High.Indices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The wave equations for the radial factor and its product with the cubic time factor. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p a m₀ R b y r s t χ d : ℝ}
variable {x : Space n} {z : ℝ × Space n}

theorem wave_from_smooth {w : ℝ × Space n → ℝ}
    (hw : ∀ z ∈ forwardDomain n, ContDiffAt ℝ 2 w z) (ht : 0 ≤ t) (x : Space n) :
    forwardWave w (t,x) =
      deriv (deriv (fun y => w (y,x))) t - PDE.laplacian (fun y => w (t,y)) x :=
  forwardWave_slices (fun _ hz => (hw _ hz).contDiffWithinAt) ht
    (fun u hu => (hw (u,x) hu).comp (f := fun y => (y,x)) u
      (contDiffAt_id.prodMk contDiffAt_const))

theorem box_coefficient (a : ℝ) (n : ℕ) (hd : 0 < s^2+r^2) :
    (-1/(s^2+r^2)+(a+5)*s^2/(s^2+r^2)^2) -
      (-(n:ℝ)/(s^2+r^2)+(a+5)*r^2/(s^2+r^2)^2) =
      ((2*m n+a+5)*s^2+(2*m n-a-5)*r^2)/(s^2+r^2)^2 := by
  unfold m
  field_simp
  ring

theorem barrierF_wave (a : ℝ) (hR : 0 < R) (ht : 0 ≤ t) (x : Space n) :
    forwardWave (barrierF a R) (t,x) =
      (a+3)*barrierF a R (t,x) *
        (((2*m n+a+5)*(1+t+R)^2+(2*m n-a-5)*‖x‖^2)/barrierQ R (t,x)^2) := by
  have hw : ∀ z ∈ forwardDomain n, ContDiffAt ℝ 2 (barrierF a R) z :=
    fun _ hz => (barrierF_smooth a hR hz).of_le (by simp)
  rw [wave_from_smooth hw ht x, barrierF_time_two a hR ht x,
    barrierF_laplacian a hR ht x, ← mul_sub]
  exact congrArg ((a+3)*barrierF a R (t,x) * ·)
    (box_coefficient (s := 1+t+R) (r := ‖x‖) a n (by positivity))

def barePhi (a R : ℝ) (z : ℝ × Space n) : ℝ :=
  z.1^3 * barrierF a R z

theorem barePhi_smooth (a : ℝ) (hR : 0 < R) (hz : z ∈ forwardDomain n) :
    ContDiffAt ℝ 2 (barePhi a R) z :=
  (contDiffAt_fst.pow 3).mul ((barrierF_smooth a hR hz).of_le (by simp))

theorem cubic_two (t : ℝ) : deriv (deriv (fun u : ℝ => u^3)) t = 6*t := by
  have h := iteratedDeriv_pow (𝕜 := ℝ) (x := t) 3 2
  rw [iteratedDeriv_eq_iterate] at h
  simpa [Function.iterate_succ_apply, Nat.descFactorial] using h

theorem barePhi_wave_product (a : ℝ) (hR : 0 < R) (ht : 0 ≤ t) (x : Space n) :
    forwardWave (barePhi a R) (t,x) =
      6*t*barrierF a R (t,x) + 6*t^2*deriv (fun u => barrierF a R (u,x)) t +
      t^3 * forwardWave (barrierF a R) (t,x) := by
  have hw : ∀ z ∈ forwardDomain n, ContDiffAt ℝ 2 (barrierF a R) z :=
    fun _ hz => (barrierF_smooth a hR hz).of_le (by simp)
  have hu : ContDiffAt ℝ 2 (fun u => barrierF a R (u,x)) t :=
    (hw (t,x) ht).comp (f := fun y => (y,x)) t (contDiffAt_id.prodMk contDiffAt_const)
  have hv : ∀ z ∈ forwardDomain n, ContDiffAt ℝ 2 (barePhi a R) z :=
    fun _ hz => barePhi_smooth a hR hz
  rw [wave_from_smooth hv ht x, wave_from_smooth hw ht x]
  simp only [barePhi]
  rw [deriv_two_mul (f := fun u : ℝ => u^3) (contDiffAt_id.pow 3) hu, cubic_two,
    deriv_pow_field, PDE.laplacian_const_smul (t^3) (fun y => barrierF a R (t,y)) x]
  norm_num
  ring

end Strauss.High.Grid
end
