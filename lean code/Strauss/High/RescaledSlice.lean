module

public import Strauss.High.RescaledCost
public import Strauss.High.PatchScalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two slice bounds after extending by zero off the cylinder. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {a b p L R M c C z σ δ r t A Ω : ℝ} {i : Index n}
variable {F K : Set (ℝ × Space n)} {E w W : ℝ × Space n → ℝ}
variable {u : SpacetimeTest n}
variable {P : Set (ℝ × Space n)}

theorem rescaled_lower_integral (hp : 1 < p) (hW : IsWeight W)
    (hΩ : 0 < Ω) (h : ∀ y ∈ P, Ω/2 ≤ W y)
    (hs : tsupport (⇑u) ⊆ P) (hu : ∀ y, 0 ≤ u y) (ht : 0 ≤ t) :
    let A := weightAmplitude p Ω
    A/2 * (∫ x, u (t,x)^p) ≤ ∫ x, W (t,x) * ((A • u) (t,x))^p := by
  intro A
  have hi := (cost_integrable (R := 1) hp (test_slice u t) (field_slice u t)).1
  have hj := (weightedCost_integrable (σ := 1) hp hW ht
    (test_slice (A • u) t) (field_slice (A • u) t)).1
  rw [← integral_const_mul]
  apply integral_mono (hi.const_mul (A/2)) hj
  intro x
  simp only [test_smul]
  by_cases hx : (t,x) ∈ P
  · exact rescaled_power_lower hp hΩ (hu _) (h _ hx)
  · have hz := (patch_vanish u (fun hz => hx (hs hz))).1
    simp only [hz, mul_zero, Real.zero_rpow (zero_lt_one.trans hp).ne', le_refl]

theorem rescaled_slice_upper (hp : 1 < p) (hW : IsWeight W)
    (hΩ : 0 < Ω) (h : ∀ y ∈ P, W y ≤ Ω)
    (hs : tsupport (⇑u) ⊆ P) (hu : ∀ y, 0 ≤ u y) (ht : 0 ≤ t) (x : Space n) (L R : ℝ) :
    let A := weightAmplitude p Ω
    weightedCost p hp (W (t,x)) R ((A • u) (t,x)) (field (A • u) (t,x)) +
      L^2/R^2 * |dt (dt (A • u)) (t,x)| ≤
    A * (cost p hp R (u (t,x)) (field u (t,x)) + L^2/R^2 * |dt (dt u) (t,x)|) := by
  intro A
  have hA : 0 < A := Real.rpow_pos_of_pos hΩ _
  rw [test_smul, field_smul, dt_smul, dt_smul, test_smul, abs_mul, abs_of_pos hA,
    mul_add A, mul_left_comm (L^2/R^2) A]
  refine add_le_add ?_ le_rfl
  by_cases hx : (t,x) ∈ P
  · exact rescaled_cost_upper hp hΩ (hu _) (hW.2 (t,x) ht).1.le (h _ hx) _ _
  · obtain ⟨hz,_,hg,_⟩ := patch_vanish u (z := (t,x)) (fun hz => hx (hs hz))
    simp [weightedCost, cost, hz, hg, Real.zero_rpow (zero_lt_one.trans hp).ne',
      Real.zero_rpow (zero_lt_one.trans (q_bounds hp).1).ne']

theorem rescaled_upper_integral (hp : 1 < p) (hW : IsWeight W)
    (hΩ : 0 < Ω) (h : ∀ y ∈ P, W y ≤ Ω)
    (hs : tsupport (⇑u) ⊆ P) (hu : ∀ y, 0 ≤ u y) (ht : 0 ≤ t) (L R : ℝ) :
    let A := weightAmplitude p Ω
    (∫ x, weightedCost p hp (W (t,x)) R ((A • u) (t,x)) (field (A • u) (t,x)) +
      L^2/R^2 * |dt (dt (A • u)) (t,x)|) ≤
    A * ∫ x, cost p hp R (u (t,x)) (field u (t,x)) + L^2/R^2 * |dt (dt u) (t,x)| := by
  intro A
  have hi := (cost_integrable (R := R) hp (test_slice u t) (field_slice u t)).2
  have hj := (weightedCost_integrable (σ := R) hp hW ht
    (test_slice (A • u) t) (field_slice (A • u) t)).2
  have hdt (v : SpacetimeTest n) := (test_integrable (dt (dt v)) t).abs.const_mul (L^2/R^2)
  rw [← integral_const_mul]
  exact integral_mono (hj.add (hdt _)) ((hi.add (hdt _)).const_mul A)
    (fun x => rescaled_slice_upper hp hW hΩ h hs hu ht x L R)

end Strauss.High.Grid
end
