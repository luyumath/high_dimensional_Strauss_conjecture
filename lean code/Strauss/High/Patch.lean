module

public import Strauss.High.FieldSum

/-! Single cylinders and the residual after finite summation. -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {p L R M c C t : ℝ} {hp : 1 < p} {i : Index n}

/-- The three single-cylinder estimates in the positive patch lemma (Section 3.3).
Their construction is a separate step. -/
structure IsPatch (p : ℝ) (hp : 1 < p) (L R M c C z : ℝ)
    (i : Index n) (u : SpacetimeTest n) : Prop where
  supp : tsupport (⇑u) ⊆ outer L i.1 ×ˢ cube R i.2
  pos : ∀ y, 0 ≤ u y
  point : ∀ t ∈ outer L i.1, ∀ x ∈ cube R i.2,
    patchCoeff p * (u (t,x)^p + M^(p-1)*u (t,x)) - z/6 ≤ wave u (t,x)
  low : ∀ t ∈ core L i.1, c * (z * volume.real (cube R i.2)) ≤ ∫ x, u (t,x) ^ p
  high : ∀ t : ℝ, (∫ x, cost p hp R (u (t,x)) (field u (t,x)) + L^2/R^2 * |dt (dt u) (t,x)|) ≤
    C * (z * volume.real (cube R i.2))

theorem IsPatch.closed {u : SpacetimeTest n} {z : ℝ} (h : IsPatch p hp L R M c C z i u) :
    tsupport (⇑u) ⊆ cylinder L R i :=
  h.supp.trans (Set.prod_mono (outer_closed L _) (cube_subset R _))

theorem IsPatch.at_time {u : Index n → SpacetimeTest n} {ξ : Index n → ℝ}
    (h : IsPatch p hp L R M c C (ξ i) i (u i)) (t : ℝ) :
    PatchAt p hp L R t M c C ξ (fun j x => u j (t,x)) (fun j x => wave (u j) (t,x))
      (fun j x => dt (dt (u j)) (t,x)) (fun j x => field (u j) (t,x)) i := by
  refine ⟨fun x => h.pos (t,x), test_slice _ _, field_slice _ _, test_integrable _ _,
    test_integrable _ _, ?_, h.point t, h.high t, h.low t⟩
  intro x hx
  have hz := patch_vanish (u i) (z := (t,x)) (fun hy => hx (h.supp hy))
  exact ⟨hz.1,hz.2.1,hz.2.2.1⟩

/-- In terms of E = □w − |w|ᵖ, the exact residual of w + u. -/
def update (p : ℝ) (E w : ℝ × Space n → ℝ) (u : SpacetimeTest n)
    (y : ℝ × Space n) : ℝ :=
  E y + wave u y - (|w y + u y|^p - |w y|^p)

theorem update_sum (p : ℝ) (E w : ℝ × Space n → ℝ) (u : Index n → SpacetimeTest n)
    (s : Finset (Index n)) (y : ℝ × Space n) :
    update p E w (∑ i ∈ s, u i) y =
      E y + (∑ i ∈ s, wave (u i) y) - (|w y + ∑ i ∈ s, u i y|^p - |w y|^p) := by
  rw [update, wave_sum, test_sum, test_sum]

theorem update_zero {E : ℝ × Space n → ℝ} (w : ℝ × Space n → ℝ) {u : SpacetimeTest n}
    (hu : tsupport (⇑u) ⊆ positive E) {y : ℝ × Space n} (hy : E y = 0) :
    update p E w u y = 0 := by
  have hh : y ∉ tsupport (⇑u) := fun h => (show 0 < E y from (hu h).2).ne' hy
  have hv := patch_vanish u hh
  rw [update, hv.1, hv.2.1, add_zero, add_zero, sub_self, sub_zero, hy]

open Filter Topology

theorem update_cont {E w : ℝ × Space n → ℝ} (hp : 1 < p)
    (he : ContinuousOn E {y | 0 ≤ y.1}) (hw : ContinuousOn w {y | 0 ≤ y.1})
    (u : SpacetimeTest n) : ContinuousOn (update p E w u) {y | 0 ≤ y.1} :=
  (he.add (wave u).continuous.continuousOn).sub
    (((hw.add u.continuous.continuousOn).abs.rpow_const
      (fun _ _ => Or.inr (zero_le_one.trans hp.le))).sub
      (hw.abs.rpow_const fun _ _ => Or.inr (zero_le_one.trans hp.le)))

theorem update_tail {E : ℝ × Space n → ℝ} (p : ℝ) (w : ℝ × Space n → ℝ)
    (u : SpacetimeTest n) (htail : Tendsto (weighted (total E)) atTop (𝓝 0)) :
    Tendsto (weighted (total (update p E w u))) atTop (𝓝 0) := by
  obtain ⟨T,_,hT⟩ := exists_time_above_support u
  apply htail.congr'
  filter_upwards [eventually_gt_atTop T] with t ht
  have eq : (fun x => update p E w u (t,x)) = fun x => E (t,x) := by
    funext x
    have hv := patch_vanish u (z := (t,x)) fun h => ht.not_ge (hT (t,x) h).le
    rw [update, hv.1, hv.2.1, add_zero, add_zero, sub_self, sub_zero]
  simp only [weighted, total, eq]

end Strauss.High.Grid
end
