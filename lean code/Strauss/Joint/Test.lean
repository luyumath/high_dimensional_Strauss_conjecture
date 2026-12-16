module

public import Strauss.Weak.TestDerivatives
public import Strauss.Ten.TestOperators
import PDE.FDeriv.Operators

/-! The two realizations of the test functions in (1.3). -/

public section

namespace Strauss.Ten

variable {n : ℕ}

theorem testDt_eq_dt (ψ : SpacetimeTest n) (t : ℝ) (x : Space n) :
    testDt ψ (t, x) = Weak.dt ψ (t, x) :=
  (Weak.hasDerivAt_time ψ t x).deriv

/-- The second coordinate derivatives agree with the intrinsic Laplacian on each slice. -/
theorem testBox_eq_wave (ψ : SpacetimeTest n) (z : ℝ × Space n) :
    testBox ψ z = Weak.wave ψ z := by
  obtain ⟨t, x⟩ := z
  have h : ContDiff ℝ 2 (fun y => ψ (t, y)) :=
    (ψ.contDiff.comp ((contDiff_const (c := t)).prodMk contDiff_id)).of_le (by simp)
  rw [Weak.wave_apply, testBox, Pi.sub_apply, testLap,
    ← h.contDiffAt.coordinate_laplacian_eq_laplacian]
  apply congrArg (fun a => deriv (deriv (fun s => ψ (s, x))) t - a)
  unfold PDE.laplacian
  apply Finset.sum_congr rfl
  intro i _
  rw [Weak.dx_apply]
  have hi : (fun y => Weak.dx i ψ (t, y)) =
      PDE.partialDeriv i (fun y => ψ (t, y)) :=
    funext fun y => Weak.dx_apply i ψ t y
  rw [hi]
  rfl

end Strauss.Ten
