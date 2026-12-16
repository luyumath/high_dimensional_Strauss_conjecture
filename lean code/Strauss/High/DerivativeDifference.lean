module

public import Strauss.High.ValueDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The time derivative and all spatial derivatives are controlled by the same vector sum. -/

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

open PDE.Common

def coordinateVector (i : Fin (n+1)) : ℝ × Space n :=
  Fin.cases (1,0) (fun k => (0, EuclideanSpace.single k 1)) i

theorem forwardD_field (u : SpacetimeTest n) (i : Fin (n+1)) (ht : 0 ≤ t) (x : Space n) :
    forwardD (coordinateVector i) u (t,x) = field u (t,x) i := by
  rw [forwardD_test u _ (show (t,x) ∈ forwardDomain n from ht)]
  cases i using Fin.cases with
  | zero => rw [field, timeSpaceCons_zero]; rfl
  | succ k => rw [field, timeSpaceCons_succ]; rfl

theorem lp_projection_le (i : Fin (n+1)) {b : ENNReal}
    (u : Lp (Space (n+1)) b (volume : Measure (Space n))) :
    ‖(EuclideanSpace.proj (𝕜 := ℝ) i).compLp u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) i).coeFn_compLp u] with x hx
  rw [hx]
  exact PiLp.norm_apply_le (u x) i

theorem CorrectionSequence.derivative_ae (v : ℝ × Space n) (ht : 0 ≤ t) (d : ℝ) (j : ℕ) :
    ⇑(sliceLp d (forwardD v (s.value j)) t) =ᵐ[volume]
      fun x => forwardD v (s.value j) (t,x) :=
  sliceLp_ae (forwardD_c1 (s.valid j).upper.regular v).continuousOn
    (forwardD_cone (s.valid j).upper.cone v) ht d

theorem CorrectionSequence.derivative_jump (ht : 0 ≤ t) (d : ℝ) (i : Fin (n+1)) (j : ℕ) :
    sliceLp d (forwardD (coordinateVector i) (s.value (j+1))) t -
      sliceLp d (forwardD (coordinateVector i) (s.value j)) t =
    (EuclideanSpace.proj (𝕜 := ℝ) i).compLp
      (compactLp _ (field_slice (s.patch j) t) (ENNReal.ofReal d)) := by
  let F := compactLp _ (field_slice (s.patch j) t) (ENNReal.ofReal d)
  apply Lp.ext
  refine ((Lp.coeFn_sub _ _).trans
    ((s.derivative_ae _ ht d (j+1)).sub (s.derivative_ae _ ht d j))).trans ?_
  filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) i).coeFn_compLp F,
    compactLp_ae (field_slice (s.patch j) t) (ENNReal.ofReal d)] with x hx hy
  have hf : F x = field (s.patch j) (t,x) := hy
  change forwardD (coordinateVector i) (s.value (j+1)) (t,x) -
    forwardD (coordinateVector i) (s.value j) (t,x) = _
  rw [hx, hf, s.add j, forwardD_add ((s.valid j).upper.regular.of_le (by norm_num))
    ((s.patch j).contDiff.contDiffOn.of_le (by simp)) _ (show (t,x) ∈ forwardDomain n from ht),
    Pi.add_apply, add_sub_cancel_left, forwardD_field _ _ ht]
  rfl

theorem CorrectionSequence.derivative_difference (ht : 0 ≤ t) (d : ℝ)
    (i : Fin (n+1)) (N J : ℕ) :
    let V := fun j => compactLp _ (field_slice (s.patch j) t) (ENNReal.ofReal d)
    ‖sliceLp d (forwardD (coordinateVector i) (s.value N)) t -
      sliceLp d (forwardD (coordinateVector i) (s.value J)) t‖ ≤
      ‖(∑ j ∈ Finset.range N, V j) - ∑ j ∈ Finset.range J, V j‖ := by
  intro V
  let A := (EuclideanSpace.proj (𝕜 := ℝ) i).compLpₗ (ENNReal.ofReal d)
    (volume : Measure (Space n))
  have h := range_difference
    (fun j => sliceLp d (forwardD (coordinateVector i) (s.value j)) t)
    (fun j => A (V j)) (s.derivative_jump ht d i) N J
  rw [h, ← map_sum, ← map_sum, ← map_sub]
  exact lp_projection_le i _

end Strauss.High.Grid
end
