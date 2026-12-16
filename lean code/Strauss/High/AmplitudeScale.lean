module

public import Strauss.High.AmplitudeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Radial scaling of the displacement and velocity terms. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open scoped SchwartzMap FourierTransform RealInnerProductSpace
variable {n k m₀ j D : ℕ} {ρ N A B : ℝ} {F : 𝓢(Space n, ℂ)}


theorem displacement_scale (hn : 1 ≤ n) (hN : 0 ≤ N) (hA : 0 ≤ A) (C : ℝ)
    (hC : 0 ≤ C) (D : ℕ) :
    C * N^n * (A / (1+N)^(D+1)) ≤ C * A * N^(n-1) / (1+N)^D := by
  rw [pow_succ, show N^n = N^(n-1) * N by rw [← pow_succ, Nat.sub_add_cancel hn]]
  field_simp
  nlinarith [show 0 ≤ C*A*N^(n-1) by positivity]

theorem amplitude_scale (hn : 1 ≤ n) (hN : 0 ≤ N) (hA : 0 ≤ A) (D : ℕ)
    (B : ℝ) {s : ℂ} (hs : ‖s‖ = 1) (c : ℂ) :
    ‖c * (N:ℂ)^n‖ * (A / (1+N)^(D+1)) +
      ‖c * s * (N:ℂ)^(n-1)‖ * (B / (1+N)^D) ≤
    (‖c‖*A + ‖c‖*B) * N^(2*m n) * (1+N)^(-(D:ℝ)) := by
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hN,
    hs, mul_one]
  rw [← pow_dimension_pred hn, Real.rpow_neg (by positivity), Real.rpow_natCast]
  apply (add_le_add_left (displacement_scale hn hN hA ‖c‖ (norm_nonneg _) D) _).trans
  exact le_of_eq (by ring)

end Strauss.High.Grid
end
