module

public import Strauss.High.WeightedAssembly
public import Strauss.High.Patch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weighted residual after adding a smooth test function. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
open scoped Classical
variable {n : ℕ} {p L R t M c C σ δ r : ℝ} {s : Finset (Index n)} {x : Space n}
variable {ι : Type*} {I : Finset ι}
variable {hp : 1 < p} {i : Index n} {W : ℝ × Space n → ℝ}

theorem IsWeightedPatch.at_time {u : Index n → SpacetimeTest n} {ξ : Index n → ℝ}
    (h : IsWeightedPatch p hp W L R M c C (ξ i) i (u i)) (t : ℝ) (ht : 0 ≤ t) :
    WeightedPatchAt p hp (fun x => W (t,x)) L R t M c C ξ (fun j x => u j (t,x)) (fun j x => wave (u j) (t,x))
      (fun j x => dt (dt (u j)) (t,x)) (fun j x => field (u j) (t,x)) i := by
  refine ⟨fun x => h.pos (t,x), test_slice _ _, field_slice _ _, test_integrable _ _,
    test_integrable _ _, ?_, h.point t, h.high t ht, h.low t ht⟩
  intro x hx
  have hz := patch_vanish (u i) (z := (t,x)) (fun hy => hx (h.supp hy))
  exact ⟨hz.1,hz.2.1,hz.2.2.1⟩

/-- In terms of E = □w − W|w|ᵖ, the exact residual of w + u. -/
def weightedUpdate (p : ℝ) (W E w : ℝ × Space n → ℝ) (u : SpacetimeTest n)
    (y : ℝ × Space n) : ℝ :=
  E y + wave u y - W y * (|w y + u y|^p - |w y|^p)

theorem weightedUpdate_sum (p : ℝ) (E w : ℝ × Space n → ℝ) (u : Index n → SpacetimeTest n)
    (s : Finset (Index n)) (y : ℝ × Space n) :
    weightedUpdate p W E w (∑ i ∈ s, u i) y =
      E y + (∑ i ∈ s, wave (u i) y) - W y * (|w y + ∑ i ∈ s, u i y|^p - |w y|^p) := by
  rw [weightedUpdate, wave_sum, test_sum, test_sum]

theorem weightedUpdate_zero {E : ℝ × Space n → ℝ} (w : ℝ × Space n → ℝ) {u : SpacetimeTest n}
    (hu : tsupport (⇑u) ⊆ positive E) {y : ℝ × Space n} (hy : E y = 0) :
    weightedUpdate p W E w u y = 0 := by
  have hh : y ∉ tsupport (⇑u) := fun h => (show 0 < E y from (hu h).2).ne' hy
  have hv := patch_vanish u hh
  rw [weightedUpdate, hv.1, hv.2.1, add_zero, add_zero, sub_self, mul_zero, sub_zero, hy]

open Filter Topology

theorem weightedUpdate_cont {E w : ℝ × Space n → ℝ} (hp : 1 < p) (hW : IsWeight W)
    (he : ContinuousOn E {y | 0 ≤ y.1}) (hw : ContinuousOn w {y | 0 ≤ y.1})
    (u : SpacetimeTest n) : ContinuousOn (weightedUpdate p W E w u) {y | 0 ≤ y.1} :=
  (he.add (wave u).continuous.continuousOn).sub
    ((hW.1.mono (fun _ hy => ⟨hy, mem_univ _⟩)).mul (((hw.add u.continuous.continuousOn).abs.rpow_const
      (fun _ _ => Or.inr (zero_le_one.trans hp.le))).sub
      (hw.abs.rpow_const fun _ _ => Or.inr (zero_le_one.trans hp.le))))

theorem weightedUpdate_tail {E : ℝ × Space n → ℝ} (p : ℝ) (w : ℝ × Space n → ℝ)
    (u : SpacetimeTest n) (htail : Tendsto (weighted (total E)) atTop (𝓝 0)) :
    Tendsto (weighted (total (weightedUpdate p W E w u))) atTop (𝓝 0) := by
  obtain ⟨T,_,hT⟩ := exists_time_above_support u
  apply htail.congr'
  filter_upwards [eventually_gt_atTop T] with t ht
  have eq : (fun x => weightedUpdate p W E w u (t,x)) = fun x => E (t,x) := by
    funext x
    have hv := patch_vanish u (z := (t,x)) fun h => ht.not_ge (hT (t,x) h).le
    rw [weightedUpdate, hv.1, hv.2.1, add_zero, add_zero, sub_self, mul_zero, sub_zero]
  simp only [weighted, total, eq]

end Strauss.High.Grid
end
