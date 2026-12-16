module

public import Strauss.High.LevelRegion
public import Strauss.High.IterationScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Induction hypotheses for the iteration in Section 3.5. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p r t σ θ c C : ℝ} {j : ℕ}
variable {w₀ w E : ℝ × Space n → ℝ}

/-- The initial state and all uniform-in-time bounds that must be preserved. -/
structure AdmissibleStep (p r θ : ℝ) (w₀ : ℝ × Space n → ℝ) (j : ℕ)
    (w : ℝ × Space n → ℝ) : Prop where
  upper : IsSupersolution p r w
  traces : ∀ x, w (0,x) = w₀ (0,x) ∧
    derivWithin (fun s => w (s,x)) time 0 = derivWithin (fun s => w₀ (s,x)) time 0
  floor : ∀ t ≥ 0, ∀ x, (2 : ℝ)^(-(j : ℝ)) * excess p w₀ (t,x) ≤ excess p w (t,x)
  bound : maxMass (total (excess p w)) ≤ (1-θ)^j * maxMass (total (excess p w₀))

theorem AdmissibleStep.start (hw : IsSupersolution p r w₀) (θ : ℝ) :
    AdmissibleStep p r θ w₀ 0 w₀ := by
  refine ⟨hw, fun _ => ⟨rfl,rfl⟩, ?_, ?_⟩
  · intro t _ x
    simp
  · simp

theorem dyadic_step (j : ℕ) (a : ℝ) :
    (2 : ℝ)^(-((↑(j+1)) : ℝ)) * a = ((2 : ℝ)^(-(j : ℝ)) * a)/2 := by
  rw [Nat.cast_succ, neg_add, Real.rpow_add zero_lt_two,
    Real.rpow_neg zero_le_two 1, Real.rpow_one]
  ring

theorem AdmissibleStep.advance {u : ℝ × Space n → ℝ}
    (hw : AdmissibleStep p r θ w₀ j w) (hθ : θ < 1)
    (hu : IsSupersolution p r u) (htr : ∀ x, u (0,x) = w (0,x) ∧
      derivWithin (fun s => u (s,x)) time 0 = derivWithin (fun s => w (s,x)) time 0)
    (half : ∀ t ≥ 0, ∀ x, excess p w (t,x)/2 ≤ excess p u (t,x))
    (decay : maxMass (total (excess p u)) ≤ (1-θ)*maxMass (total (excess p w))) :
    AdmissibleStep p r θ w₀ (j+1) u := by
  refine ⟨hu, ?_, ?_, ?_⟩
  · intro x
    exact ⟨(htr x).1.trans (hw.traces x).1, (htr x).2.trans (hw.traces x).2⟩
  · intro t ht x
    rw [dyadic_step]
    exact (div_le_div_of_nonneg_right (hw.floor t ht x) zero_le_two).trans (half t ht x)
  · rw [pow_succ', mul_assoc]
    exact decay.trans (mul_le_mul_of_nonneg_left hw.bound (sub_nonneg.mpr hθ.le))

end Strauss.High.Grid
end
