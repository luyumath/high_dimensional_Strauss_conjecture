module

public import Strauss.High.TestPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The product of the weight and the test is a bounded multiplier on each time slice. -/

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

theorem weighted_test (hW : Weak.IsWeight W) (ht : 0 ≤ t)
    (_hA : 0 ≤ A) (hψ : ∀ z, ‖ψ z‖ ≤ A) :
    AEStronglyMeasurable (fun x => W (t,x) * ψ (t,x)) volume ∧
    ∀ x, ‖W (t,x) * ψ (t,x)‖ ≤ A := by
  have h : ContinuousOn W (forwardDomain n) := hW.1.mono fun _ hy => ⟨hy,mem_univ _⟩
  refine ⟨((slice_cont h ht).mul (test_slice ψ t).1).aestronglyMeasurable,?_⟩
  intro x
  obtain ⟨ha,hb⟩ := hW.2 (t,x) ht
  rw [norm_mul,Real.norm_of_nonneg ha.le]
  exact (mul_le_mul hb (hψ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul A)

theorem nonlinear_integrable
    (hp' : 1 < p) (hW : Weak.IsWeight W) (ht : 0 ≤ t)
    (hA : 0 ≤ A) (hψ : ∀ z, ‖ψ z‖ ≤ A)
    (hw : ⇑z =ᵐ[volume] fun x => w (t,x)) :
    Integrable (fun x => W (t,x) * |w (t,x)|^p * ψ (t,x)) := by
  have hp₀ := zero_lt_one.trans hp'
  have hi := (MemLp.ae_eq hw (Lp.memLp z)).integrable_norm_rpow
    (ENNReal.ofReal_pos.mpr hp₀).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp₀.le] at hi
  obtain ⟨hk,hk'⟩ := weighted_test hW ht hA hψ
  have he (x : Space n) (a : ℝ) := mul_right_comm (W (t,x)) (ψ (t,x)) a
  simpa only [Real.norm_eq_abs,he] using
    hi.bdd_mul hk (Eventually.of_forall hk')

theorem nonlinear_pair_le
    (hp' : 1 < p) (hW : Weak.IsWeight W) (ht : 0 ≤ t)
    (hA : 0 ≤ A) (hψ : ∀ z, ‖ψ z‖ ≤ A)
    (hw : ⇑z =ᵐ[volume] fun x => w (t,x))
    (hu : ⇑y =ᵐ[volume] fun x => U (t,x)) :
    ‖(∫ x, W (t,x) * |w (t,x)|^p * ψ (t,x)) -
      ∫ x, W (t,x) * |U (t,x)|^p * ψ (t,x)‖ ≤
      A * p * (‖z‖ + ‖y‖)^(p-1) * ‖z-y‖ := by
  obtain ⟨hk,hk'⟩ := weighted_test hW ht hA hψ
  rw [← integral_sub (nonlinear_integrable hp' hW ht hA hψ hw)
    (nonlinear_integrable hp' hW ht hA hψ hu),Real.norm_eq_abs]
  refine (abs_integral_le_integral_abs).trans ?_
  have he (x : Space n) (a : ℝ) := mul_right_comm (W (t,x)) (ψ (t,x)) a
  simpa only [he] using integral_weighted_power hp' hA hk hk' hw hu

end Strauss.High.Grid
end
