module

public import Strauss.High.WeightedUpdate
public import Strauss.High.SlicesBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weighted estimates on each nonnegative time slice. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
open scoped Classical
variable {n : ℕ} {p L R t M c C σ δ r : ℝ} {s : Finset (Index n)} {x : Space n}
variable {ι : Type*} {I : Finset ι}
variable {E w W : ℝ × Space n → ℝ} {F : Set (ℝ × Space n)}

set_option maxHeartbeats 1200000 in
theorem weighted_slice_bounds (hp : 1 < p) (hW : IsWeight W) (hc : 0 < c) (hC : 0 < C)
    (hL : 0 < L) (hr : 0 < R) (hσ : R ≤ σ) (hm : 0 ≤ M)
    (hsmall : R^2/L^2 + M^(p-1)*R^2 ≤ gamma0 p c C)
    (he : ContinuousOn E {y | 0 ≤ y.1}) (hw : ContinuousOn w {y | 0 ≤ y.1})
    (hout : ∀ t ≥ 0, ∀ x, t + r < ‖x‖ → E (t,x) = 0)
    (hn : ∀ t ≥ 0, ∀ x, 0 ≤ E (t,x))
    (hs : (s : Set (Index n)) = selected F L R) {ξ : Index n → ℝ}
    (hx : ∀ i ∈ s, 0 < ξ i)
    (ho : ∀ i ∈ s, ∀ y ∈ cylinder L R i, ξ i ≤ E y ∧ E y ≤ 2 * ξ i ∧ |w y| ≤ M)
    (u : Index n → SpacetimeTest n)
    (h : ∀ i ∈ s, IsWeightedPatch p hp W L R M c C (ξ i) i (u i))
    (hu : tsupport (⇑(∑ i ∈ s, u i)) ⊆ positive E)
    (t : ℝ) (ht : 0 ≤ t) :
    let v := ∑ i ∈ s, u i
    (∀ x, E (t,x)/2 ≤ weightedUpdate p W E w v (t,x)) ∧
    (∫ x, weightedCost p hp (W (t,x)) σ (v (t,x)) (field v (t,x))) ≤ 3^p * C * total E t ∧
    total (weightedUpdate p W E w v) t ≤ (1 + cTwo p C * gamma0 p c C) * total E t -
      cOne p c * ∫ x in slice F t, E (t,x) ∧
    ∀ D B : Set (Space n), (∀ x ∈ closure D, (t,x) ∈ F) →
      2 * Real.sqrt n * R < sInf (Set.image2 dist (closure D) Bᶜ) →
      c/2 * (∫ x in D, E (t,x)) ≤ ∫ x in B, v (t,x) ^ p := by
  have hnext := slice_integrable (r := r) (weightedUpdate_cont hp hW he hw (∑ i ∈ s, u i))
    (fun t' ht' x hy => weightedUpdate_zero w hu (hout t' ht' x hy)) ht
  have res := assemble_weighted_at hp hW ht hc hC hL hr hσ hm hsmall hs hx
    (t := t) (v := fun x => w (t,x)) (e := fun x => E (t,x))
    (a := fun i x => u i (t,x)) (b := fun i x => wave (u i) (t,x))
    (d := fun i x => dt (dt (u i)) (t,x)) (g := fun i x => field (u i) (t,x))
    (fun i hi ht' x hx' => ho i hi (t,x) ⟨ht',hx'⟩)
    (slice_integrable he hout ht) (hn t ht) hnext
    (fun x => weightedUpdate_sum (W := W) p E w u s (t,x))
    (fun i hi => IsWeightedPatch.at_time (u := u) (ξ := ξ) (h i hi) t ht)
    (fun i _ => integral_wave_le (u i) t)
  simpa only [field_sum, test_sum, total] using res

end Strauss.High.Grid
end
