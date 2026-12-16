module

public import Strauss.High.NonlinearPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two spatial pairings in the proof of the weak limit lemma. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p r t σ θ c C : ℝ} {j : ℕ}
variable {w₀ w E : ℝ × Space n → ℝ}
variable {hp : 1 < p} (s : CorrectionSequence p hp r σ c C w₀)
variable {T : ℝ}
variable {d e : ℝ} {v : ℝ × Space n} {N J : ℕ}
variable {ε D B A : ℝ}
variable {V : ℝ × Space n → ℝ}
variable {u : Weak.SolutionCurve n p (q p hp)}
variable {W U : ℝ × Space n → ℝ}
variable {wseq : ℕ → ℝ × Space n → ℝ}


variable {ψ : SpacetimeTest n}
variable {z y : Lp ℝ (ENNReal.ofReal p) (volume : Measure (Space n))}

theorem linear_pair_le (hp' : 1 < p) (φ : SpacetimeTest n) (ht : 0 ≤ t)
    (hw : ⇑z =ᵐ[volume] fun x => w (t,x)) (hu : ⇑y =ᵐ[volume] fun x => U (t,x)) :
    ‖(∫ x, w (t,x) * φ (t,x)) - ∫ x, U (t,x) * φ (t,x)‖ ≤
      ‖sliceLp (Real.conjExponent p) φ t‖ * ‖z-y‖ := by
  have hd : ⇑(z-y) =ᵐ[volume] fun x => w (t,x) - U (t,x) := (Lp.coeFn_sub z y).trans (hw.sub hu)
  rw [← integral_sub (holder_test hp' φ ht hw).1 (holder_test hp' φ ht hu).1, mul_comm]
  simpa only [sub_mul] using (holder_test hp' φ ht hd).2

theorem residual_pair_le
    (hp' : 1 < p) (hW : Weak.IsWeight W) (ht : 0 ≤ t)
    (hA : 0 ≤ A) (hψ : ∀ z, ‖ψ z‖ ≤ A)
    (hw : ⇑z =ᵐ[volume] fun x => w (t,x))
    (hu : ⇑y =ᵐ[volume] fun x => U (t,x)) :
    ‖(∫ x, Weak.residual p W w ψ (t,x)) - ∫ x, Weak.residual p W U ψ (t,x)‖ ≤
      (‖sliceLp (Real.conjExponent p) (Weak.wave ψ) t‖ +
        A * p * (‖z‖ + ‖y‖)^(p-1)) * ‖z-y‖ := by
  unfold Weak.residual
  rw [integral_sub (holder_test hp' (Weak.wave ψ) ht hw).1
    (nonlinear_integrable hp' hW ht hA hψ hw),
    integral_sub (holder_test hp' (Weak.wave ψ) ht hu).1
    (nonlinear_integrable hp' hW ht hA hψ hu), sub_sub_sub_comm,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    (linear_pair_le hp' (Weak.wave ψ) ht hw hu)
    (nonlinear_pair_le hp' hW ht hA hψ hw hu))

end Strauss.High.Grid
end
