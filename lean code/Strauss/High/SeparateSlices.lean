module

public import Strauss.High.ZeroData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform distance bound and separation of a family of solutions at t = 1. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p r t σ θ c C : ℝ} {j : ℕ}
variable {w₀ w E : ℝ × Space n → ℝ}
variable {hp : 1 < p} {s : CorrectionSequence p hp r σ c C w₀}
variable {T : ℝ}
variable {d e : ℝ} {v : ℝ × Space n} {N J : ℕ}
variable {ε D B A : ℝ}
variable {V : ℝ × Space n → ℝ}
variable {u : Weak.SolutionCurve n p (q p hp)}
variable {W U : ℝ × Space n → ℝ}
variable {wseq : ℕ → ℝ × Space n → ℝ}
variable {ψ : SpacetimeTest n} {f g : SpatialTest n}
variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (q p hp))]

theorem CorrectionSequence.ConvergesTo.distance_scale (hl : s.ConvergesTo u)
    (hs : u.Supported r)
    (hσ : 0 < σ) (hC : 0 < C) (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (hM : maxMass (total (excess p w₀)) ≤ D * ε^p) (ht : t ∈ Icc 0 T) :
    sliceDistance t (fun x => w₀ (t,x)) u ≤
      ((3:ℝ)^p * C * Real.exp T * D / (cOne p c / 4)) * σ^2 * ε^p := by
  refine (hl.first_distance hs hσ hC hθ hθ' ht).trans ?_
  have hl' := mul_le_mul_of_nonneg_left hM
    (show 0 ≤ (3:ℝ)^p * C * Real.exp T by positivity)
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hl' hθ.le)
    (sq_nonneg σ)).trans_eq (by ring)

theorem separate_slices (hw : IsSupersolution p r w₀)
    (hC : 0 < C) (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (hE : ∀ t : ℝ, 0 < t → ∀ x : Space n, ‖x‖ < t → 0 < excess p w₀ (t,x))
    (v : Ioc (0 : ℝ) 1 → Weak.SolutionCurve n p (q p hp))
    (S : ∀ a : Ioc (0 : ℝ) 1, CorrectionSequence p hp r (a : ℝ) c C w₀)
    (hl : ∀ a, (S a).ConvergesTo (v a))
    (hr : ∀ a, (v a).Regular) (hs : ∀ a, (v a).Supported r)
    (hex : ∀ a, ExactLp p (v a).value) :
    ∃ τ : ℕ → Ioc (0 : ℝ) 1, (τ 0 : ℝ) = 1 ∧
      ∀ i j, i ≠ j →
        0 < ‖(v (τ i)).inLp 1 - (v (τ j)).inLp 1‖ ∧
        ¬ (v (τ i)).value =ᵐ[spaceTimeMeasure n] (v (τ j)).value := by
  have hm := hw.mass_pos hp zero_le_one
    (hE 1 zero_lt_one 0 (by simp))
  have hA : 0 < ((3:ℝ)^p * C * Real.exp 1 * maxMass (total (excess p w₀))) / (cOne p c / 4) := by positivity
  exact separate_at_one hp v (slice_cont hw.regular.continuousOn zero_le_one)
    (slice_support hw.cone zero_le_one) hA hr hs hex
    (fun a => (hl a).first_distance (hs a) a.property.1 hC hθ hθ'
      (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩))

end Strauss.High.Grid
end
