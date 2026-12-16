module

public import Strauss.High.WeightedSlicesLp
public import Strauss.High.DerivativeDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spatial and temporal derivatives of the sequence on a fixed time slice. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
open scoped Classical
variable {n : ℕ} {p L R t M c C σ δ r : ℝ} {x : Space n}
variable {ι : Type*} {I : Finset ι}
variable {W w w₀ : ℝ × Space n → ℝ} {K : Set (ℝ × Space n)} {h : SpacetimeTest n}
variable {hp : 1 < p} {a b θ : ℝ} {j : ℕ}
variable {T : ℝ} (s : WeightedCorrectionSequence p hp W r σ c C w₀)
variable {d e : ℝ} {v : ℝ × Space n} {N J : ℕ}

theorem WeightedCorrectionSequence.derivative_ae (v : ℝ × Space n) (ht : 0 ≤ t) (d : ℝ) (j : ℕ) :
    ⇑(sliceLp d (forwardD v (s.value j)) t) =ᵐ[volume]
      fun x => forwardD v (s.value j) (t,x) :=
  sliceLp_ae (forwardD_c1 (s.valid j).upper.regular v).continuousOn
    (forwardD_cone (s.valid j).upper.cone v) ht d

theorem WeightedCorrectionSequence.derivative_jump (ht : 0 ≤ t) (d : ℝ) (i : Fin (n+1)) (j : ℕ) :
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

theorem WeightedCorrectionSequence.derivative_difference (ht : 0 ≤ t) (d : ℝ)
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
