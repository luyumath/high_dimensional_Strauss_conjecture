module

public import Strauss.High.SlicesBound

/-! Sections 3.4–3.5, conditional only on the construction in Section 3.3. -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace Strauss.High.Grid

open Strauss.Weak Filter Topology
variable {n : ℕ} {p r δ σ c C : ℝ} {E w : ℝ × Space n → ℝ} {K : Set (ℝ × Space n)}

/-- The exact remaining local construction, quantified before w, E, σ and K. -/
def HasPatches (n : ℕ) (p : ℝ) (hp : 1 < p) (δ c C : ℝ) : Prop :=
  ∀ (L R M z : ℝ) (i : Index n), 0 < R → R ≤ L → 0 ≤ M → 0 < z →
    M^(p-1)*R^2 ≤ 1 → z * R^(alpha p hp + 2) ≤ δ →
    ∃ u : SpacetimeTest n, IsPatch p hp L R M c C z i u

/-- One correction with all the conclusions that are used later in the construction. -/
structure Reduction (p : ℝ) (hp : 1 < p) (σ c C : ℝ) (E w : ℝ × Space n → ℝ)
    (K : Set (ℝ × Space n)) (R : ℝ) (v : SpacetimeTest n) : Prop where
  radius : 0 < R ∧ R ≤ σ
  pos : ∀ y, 0 ≤ v y
  supp : tsupport (⇑v) ⊆ positive E
  initial : ∀ x, v (0,x) = 0 ∧ dt v (0,x) = 0
  half : ∀ t ≥ 0, ∀ x, E (t,x)/2 ≤ update p E w v (t,x)
  decay : maxMass (total (update p E w v)) ≤ (1 - cOne p c / 4) * maxMass (total E)
  increment : ∀ t ≥ 0, (∫ x, cost p hp σ (v (t,x)) (field v (t,x))) ≤ 3^p * C * total E t
  lower : ∀ t ≥ 0, ∀ D B : Set (Space n), (∀ x ∈ closure D, (t,x) ∈ K) →
    2 * Real.sqrt n * R < sInf (Set.image2 dist (closure D) Bᶜ) →
    c/2 * (∫ x in D, E (t,x)) ≤ ∫ x in B, v (t,x) ^ p

set_option maxHeartbeats 1400000 in
theorem reduce_pos (hp : 1 < p) (hc : 0 < c) (hC : 0 < C) (hδ : 0 < δ)
    (patch : HasPatches n p hp δ c C)
    (he : ContinuousOn E {y | 0 ≤ y.1}) (hw : ContinuousOn w {y | 0 ≤ y.1})
    (hout : ∀ t ≥ 0, ∀ x, t + r < ‖x‖ → E (t,x) = 0)
    (hn : ∀ t ≥ 0, ∀ x, 0 ≤ E (t,x)) (hz : ∀ x, E (0,x) = 0)
    (htail : Tendsto (weighted (total E)) atTop (𝓝 0)) (hm : 0 < maxMass (total E))
    (hσ : 0 < σ) (hK : IsCompact K) (hk : K ⊆ positive E) :
    ∃ R v, Reduction p hp σ c C E w K R v := by
  have hw' : ContinuousOn w {y | 0 < y.1} :=
    hw.mono fun y hy => show 0 ≤ y.1 from (show 0 < y.1 from hy).le
  obtain ⟨F,L,R,M,s,hF,hKF,hmiss,hL,hR,hRL,hRσ,hM,hsmall,hsize,hs,hi⟩ :=
    choose_grid hp hc hC hσ hδ he hw' hout hn hz htail hm hK hk
  have hex (i : Index n) : ∃ u : SpacetimeTest n,
      i ∈ s → IsPatch p hp L R M c C (xi E L R i) i u := by
    by_cases h : i ∈ s
    · obtain ⟨u,hu⟩ := patch L R M _ i hR hRL hM (hi i h).2.1 hsize (hi i h).2.2.1
      exact ⟨u,fun _ => hu⟩
    · exact ⟨0,fun hi' => (h hi').elim⟩
  obtain ⟨u,hu⟩ := Classical.axiomOfChoice hex
  have hsupp := support_patches (u := u) (fun i h => (hi i h).1)
    (fun i h => (hu i h).closed)
  have hres := slice_bounds hp hc hC hL hR hRσ hM hsmall he hw hout hn hs
    (ξ := xi E L R) (fun i h => (hi i h).2.1) (fun i h => (hi i h).2.2.2) u hu hsupp
  have hhalf := fun t ht => (hres t ht).1
  have hbound := contraction hp hc hC he hout hn htail hF hmiss hhalf
    (fun t ht => (hres t ht).2.2.1)
  refine ⟨R,∑ i ∈ s, u i,⟨hR,hRσ⟩,?_,hsupp,zero_initial hsupp,hhalf,hbound.2,
    fun t ht => (hres t ht).2.1, ?_⟩
  · intro y
    rw [test_sum]
    exact Finset.sum_nonneg fun i h => (hu i h).pos y
  · intro t ht D B hD hgap
    exact (hres t ht).2.2.2 D B (fun x h => hKF (hD x h)) hgap

theorem reduce_zero (hp : 1 < p) (c C : ℝ) (hσ : 0 < σ)
    (hzero : ∀ t ≥ 0, ∀ x, E (t,x) = 0) (hm : maxMass (total E) = 0) :
    Reduction p hp σ c C E w K σ 0 := by
  have hs : tsupport (⇑(0 : SpacetimeTest n)) = ∅ := by
    change tsupport (fun _ : ℝ × Space n => (0 : ℝ)) = ∅
    simp [tsupport, Function.support]
  have hu : tsupport (⇑(0 : SpacetimeTest n)) ⊆ positive E := hs ▸ Set.empty_subset _
  have hnew (t : ℝ) (ht : 0 ≤ t) (x : Space n) : update p E w 0 (t,x) = 0 :=
    update_zero w hu (hzero t ht x)
  have hmax : maxMass (total (update p E w 0)) = 0 := by
    have hz : weighted (total (update p E w 0)) '' time = {0} := by
      ext z
      constructor
      · rintro ⟨t,ht',rfl⟩
        simp [weighted,total,hnew t ht']
      · rintro rfl
        exact ⟨0,le_rfl,by simp [weighted,total,hnew 0 le_rfl]⟩
    rw [maxMass,hz,csSup_singleton]
  have hf (y : ℝ × Space n) : field (0 : SpacetimeTest n) y = 0 :=
    (patch_vanish 0 (z := y) (by rw [hs]; exact Set.notMem_empty _)).2.2.1
  have hp0 := (zero_lt_one.trans hp).ne'
  have hq0 := (zero_lt_one.trans (q_bounds hp).1).ne'
  refine ⟨⟨hσ,le_rfl⟩,fun _ => le_rfl,hu,zero_initial hu,?_,?_,?_,?_⟩
  · intro t h x
    simp [hzero t h, hnew t h]
  · simp [hm,hmax]
  · intro t h
    simp [cost,total,hf,hp0,hq0,hzero t h]
  · intro t h D B _ _
    simp [hzero t h,hp0]

/-- Sections 3.4–3.5, as an implication from the single-patch lemma.
In particular u and R precede every choice of t, D and B. -/
theorem reduce_of_patches (hp : 1 < p) (hc : 0 < c) (hC : 0 < C) (hδ : 0 < δ)
    (patch : HasPatches n p hp δ c C)
    (he : ContinuousOn E {y | 0 ≤ y.1}) (hw : ContinuousOn w {y | 0 ≤ y.1})
    (hout : ∀ t ≥ 0, ∀ x, t + r < ‖x‖ → E (t,x) = 0)
    (hn : ∀ t ≥ 0, ∀ x, 0 ≤ E (t,x)) (hz : ∀ x, E (0,x) = 0)
    (htail : Tendsto (weighted (total E)) atTop (𝓝 0))
    (hσ : 0 < σ) (hK : IsCompact K) (hk : K ⊆ positive E) :
    ∃ R v, Reduction p hp σ c C E w K R v := by
  have hb := mass_bdd (total_cont he hout) htail
  have hm := maxMass_nonneg hb (fun t ht => integral_nonneg (hn t ht))
  rcases hm.eq_or_lt with h|h
  · exact ⟨σ,0,reduce_zero hp c C hσ ((maxMass_zero_iff he hout hn htail).mp h.symm) h.symm⟩
  exact reduce_pos hp hc hC hδ patch he hw hout hn hz htail h hσ hK hk

end Strauss.High.Grid
end
