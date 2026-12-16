module

public import Strauss.High.ApproximateIdentity
public import Strauss.High.ErrorMultiplier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pairing a vanishing spacetime L¹ defect with a fixed smooth test. -/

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
variable {ψ : SpacetimeTest n} {f g : SpatialTest n}

theorem error_pair_zero {D : ℕ → ℝ × Space n → ℝ}
    (hc : ∀ j, ContinuousOn (D j) (forwardDomain n))
    (hd : Tendsto (fun j => ∫⁻ z, ‖D j z‖ₑ ∂((volume.restrict (Icc 0 T)).prod (volume : Measure (Space n))))
      atTop (𝓝 0)) (ψ : SpacetimeTest n) :
    Tendsto (fun j => ∫ t in Icc 0 T, ∫ x, D j (t,x) * ψ (t,x)) atTop (𝓝 0) := by
  obtain ⟨A,hA⟩ := ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
  have hi (j : ℕ) := slab_test_integrable (hc j) ψ T
  have ha (j : ℕ) : Integrable (fun z => (ψ z) • D j z) ((volume.restrict (Icc 0 T)).prod (volume : Measure (Space n))) := by
    simpa only [smul_eq_mul,mul_comm] using hi j
  have hz := Reuse.tendsto_integral_smul_of_tendsto_lintegral_enorm_sub
    (μ := ((volume.restrict (Icc 0 T)).prod (volume : Measure (Space n)))) (s := univ) (a := D) (b := fun _ => (0 : ℝ))
    (c := fun z => ψ z) (K := A) (ae_of_all _ hA)
    (ae_of_all _ fun _ hx => (hx (mem_univ _)).elim)
    (Eventually.of_forall ha) (by simp only [smul_zero]; exact aestronglyMeasurable_const)
    (by simpa only [Measure.restrict_univ,sub_zero] using hd)
  simp only [smul_eq_mul,mul_zero,integral_zero] at hz
  refine hz.congr' (Eventually.of_forall fun j => ?_)
  simp_rw [mul_comm (ψ _)]
  exact integral_prod _ (hi j)

end Strauss.High.Grid
end
