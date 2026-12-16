module

public import Strauss.High.WaveSpectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The two complex phases and the cancellation of one radial frequency. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open scoped SchwartzMap RealInnerProductSpace
variable {n k D : ℕ} {N t r R : ℝ} {x : Space n} {F G : 𝓢(Space n, ℂ)}
variable {s : ℂ} {j : ℤ}


theorem split_wave_phases {q : ℝ} (hq : 0 < q) (u v : ℝ) (a b c w f g : ℂ)
    (hab : a = b * (q:ℂ)) :
    c * a * (Complex.exp ((u:ℂ) * Complex.I) *
      (w * ((Real.cos v:ℂ) * f + (↑(Real.sin v / q):ℂ) * g))) =
    Complex.exp (↑(u+v) * Complex.I) *
      (c/2 * a * (w*f) + c/2 * (-Complex.I) * b * (w*g)) +
    Complex.exp (↑(u-v) * Complex.I) *
      (c/2 * a * (w*f) + c/2 * Complex.I * b * (w*g)) := by
  have hq' : (q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  rw [Complex.ofReal_div, Complex.ofReal_cos, Complex.ofReal_sin,
    Complex.ofReal_add, Complex.ofReal_sub, add_mul, sub_eq_add_neg (u:ℂ), add_mul,
    Complex.exp_add, Complex.exp_add, Complex.sin, Complex.cos, hab]
  field_simp
  ring

theorem polar_velocity_factor (hn : 2 ≤ n) (N r : ℝ) :
    (N:ℂ)^n * (r:ℂ)^(n-1) =
      (N:ℂ)^(n-1) * (r:ℂ)^(n-2) * (↑(N*r) : ℂ) := by
  have hn₁ : (N:ℂ)^n = (N:ℂ)^(n-1) * N := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hn₂ : (r:ℂ)^(n-1) = (r:ℂ)^(n-2) * r := by rw [← pow_succ]; congr 1; omega
  rw [hn₁, hn₂, Complex.ofReal_mul]
  ring

end Strauss.High.Grid
end
