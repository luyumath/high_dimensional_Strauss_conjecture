module

public import Strauss.High.Reuse.SquaredRadius
public import Strauss.High.RadiusPower
public import Strauss.High.Polar
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The coordinate derivative and both lines of the radial Laplacian computation in Section 3.3 (1). -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ}

def radialPower (k : ℝ) (y : Space n) : ℝ := profile k ‖y‖

theorem radialPower_smooth (k : ℝ) : ContDiff ℝ ∞ (radialPower (n := n) k) :=
  (show ContDiff ℝ ∞ (fun y : Space n => 1 + ‖y‖^2) from
    contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne
      (fun y => (show 0 < 1 + ‖y‖^2 by positivity).ne')

theorem radialPower_partial (i : Fin n) (k : ℝ) (y : Space n) :
    PDE.partialDeriv i (radialPower k) y = -k * y i * radialPower (k+2) y := by
  have hd := radiusPower_deriv k (s := ‖y‖^2) (by positivity)
  rw [show radialPower (n := n) k = (fun x : Space n => radiusPower k (‖x‖^2)) from rfl,
    EuclideanLaplacian.partialDeriv_comp_norm_sq i hd.differentiableAt, hd.deriv]
  change 2 * y i * (-k / 2 * radialPower (k+2) y) = _
  ring

theorem radialPower_laplacian_expanded (k : ℝ) (y : Space n) :
    -PDE.laplacian (radialPower k) y =
      k * n * radialPower (k+2) y - k * (k+2) * ‖y‖^2 * radialPower (k+4) y := by
  have hy : 0 < 1 + ‖y‖^2 := by positivity
  rw [show radialPower (n := n) k = (fun x : Space n => radiusPower k (‖x‖^2)) from rfl,
    laplacian_comp_norm_sq (radiusPower k) y (radiusPower_smooth k hy),
    radiusPower_second k hy, (radiusPower_deriv k hy).deriv]
  change -(4 * ‖y‖ ^ 2 * (k * (k+2) / 4 * radialPower (k+4) y) +
    2 * (n : ℝ) * (-k / 2 * radialPower (k+2) y)) = _
  ring

theorem radialPower_shift (k : ℝ) (y : Space n) :
    radialPower k y = (1 + ‖y‖^2) * radialPower (k+2) y := by
  have hy : 0 < 1 + ‖y‖^2 := by positivity
  unfold radialPower profile
  rw [show -k/2 = 1 + -(k+2)/2 by ring, Real.rpow_add hy, Real.rpow_one]

theorem radialPower_laplacian (k : ℝ) (y : Space n) :
    -PDE.laplacian (radialPower k) y =
      k * ((n : ℝ) + (n-k-2) * ‖y‖^2) * radialPower (k+4) y := by
  rw [radialPower_laplacian_expanded, radialPower_shift (k+2), show k+2+2 = k+4 by ring]
  ring

end Strauss.High.Grid
end
