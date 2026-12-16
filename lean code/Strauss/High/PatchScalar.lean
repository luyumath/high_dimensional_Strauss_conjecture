module

public import Strauss.High.Patch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Multiplication of a compact correction by a constant amplitude. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {a b p L R M c C z σ δ r t A Ω : ℝ} {i : Index n}
variable {F K : Set (ℝ × Space n)} {E w W : ℝ × Space n → ℝ}
variable {u : SpacetimeTest n}
open PDE.Common

theorem test_smul (A : ℝ) (u : SpacetimeTest n) (y : ℝ × Space n) :
    (A • u) y = A * u y := rfl

theorem dt_smul (A : ℝ) (u : SpacetimeTest n) :
    dt (A • u) = A • dt u := by
  unfold dt
  exact map_smul _ _ _

theorem dx_smul (A : ℝ) (u : SpacetimeTest n) (j : Fin n) :
    dx j (A • u) = A • dx j u := by
  unfold dx
  exact map_smul _ _ _

theorem wave_smul (A : ℝ) (u : SpacetimeTest n) :
    wave (A • u) = A • wave u := by
  simp only [wave, dt_smul, dx_smul, smul_sub, Finset.smul_sum]

theorem field_smul (A : ℝ) (u : SpacetimeTest n) (y : ℝ × Space n) :
    field (A • u) y = A • field u y := by
  apply PiLp.ext
  intro j
  rw [WithLp.ofLp_smul, Pi.smul_apply]
  cases j using Fin.cases with
  | zero => simp only [field, timeSpaceCons_zero, dt_smul, test_smul, smul_eq_mul]
  | succ j => simp only [field, timeSpaceCons_succ, dx_smul, test_smul, smul_eq_mul]

theorem test_smul_support (A : ℝ) (u : SpacetimeTest n) :
    tsupport (⇑(A • u)) ⊆ tsupport (⇑u) :=
  tsupport_smul_subset_right (fun _ => A) (⇑u)

end Strauss.High.Grid
end
