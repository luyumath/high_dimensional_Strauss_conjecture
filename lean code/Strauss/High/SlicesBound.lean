module

public import Strauss.High.Patch

/-! The same finite sum works on every time slice and for all local tests. -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace Strauss.High.Grid

open Strauss.Weak Filter Topology
variable {n : ℕ} {p L R M c C r σ : ℝ} {s : Finset (Index n)}
variable {E w : ℝ × Space n → ℝ} {K F : Set (ℝ × Space n)}

theorem support_patches {u : Index n → SpacetimeTest n}
    (hs : ∀ i ∈ s, cylinder L R i ⊆ positive E)
    (hu : ∀ i ∈ s, tsupport (⇑(u i)) ⊆ cylinder L R i) :
    tsupport (⇑(∑ i ∈ s, u i)) ⊆ positive E :=
  test_sum_support fun i hi => (hu i hi).trans (hs i hi)

set_option maxHeartbeats 1200000 in
theorem slice_bounds (hp : 1 < p) (hc : 0 < c) (hC : 0 < C)
    (hL : 0 < L) (hr : 0 < R) (hσ : R ≤ σ) (hm : 0 ≤ M)
    (hsmall : R^2/L^2 + M^(p-1)*R^2 ≤ gamma0 p c C)
    (he : ContinuousOn E {y | 0 ≤ y.1}) (hw : ContinuousOn w {y | 0 ≤ y.1})
    (hout : ∀ t ≥ 0, ∀ x, t + r < ‖x‖ → E (t,x) = 0)
    (hn : ∀ t ≥ 0, ∀ x, 0 ≤ E (t,x))
    (hs : (s : Set (Index n)) = selected F L R) {ξ : Index n → ℝ}
    (hx : ∀ i ∈ s, 0 < ξ i)
    (ho : ∀ i ∈ s, ∀ y ∈ cylinder L R i, ξ i ≤ E y ∧ E y ≤ 2 * ξ i ∧ |w y| ≤ M)
    (u : Index n → SpacetimeTest n)
    (h : ∀ i ∈ s, IsPatch p hp L R M c C (ξ i) i (u i))
    (hu : tsupport (⇑(∑ i ∈ s, u i)) ⊆ positive E)
    (t : ℝ) (ht : 0 ≤ t) :
    let v := ∑ i ∈ s, u i
    (∀ x, E (t,x)/2 ≤ update p E w v (t,x)) ∧
    (∫ x, cost p hp σ (v (t,x)) (field v (t,x))) ≤ 3^p * C * total E t ∧
    total (update p E w v) t ≤ (1 + cTwo p C * gamma0 p c C) * total E t -
      cOne p c * ∫ x in slice F t, E (t,x) ∧
    ∀ D B : Set (Space n), (∀ x ∈ closure D, (t,x) ∈ F) →
      2 * Real.sqrt n * R < sInf (Set.image2 dist (closure D) Bᶜ) →
      c/2 * (∫ x in D, E (t,x)) ≤ ∫ x in B, v (t,x) ^ p := by
  have hnext := slice_integrable (r := r) (update_cont hp he hw (∑ i ∈ s, u i))
    (fun t' ht' x hy => update_zero w hu (hout t' ht' x hy)) ht
  have res := assemble_at hp hc hC hL hr hσ hm hsmall hs hx
    (t := t) (v := fun x => w (t,x)) (e := fun x => E (t,x))
    (a := fun i x => u i (t,x)) (b := fun i x => wave (u i) (t,x))
    (d := fun i x => dt (dt (u i)) (t,x)) (g := fun i x => field (u i) (t,x))
    (fun i hi ht' x hx' => ho i hi (t,x) ⟨ht',hx'⟩)
    (slice_integrable he hout ht) (hn t ht) hnext
    (fun x => update_sum p E w u s (t,x))
    (fun i hi => IsPatch.at_time (u := u) (ξ := ξ) (h i hi) t)
    (fun i _ => integral_wave_le (u i) t)
  simpa only [field_sum, test_sum, total] using res

end Strauss.High.Grid
end
