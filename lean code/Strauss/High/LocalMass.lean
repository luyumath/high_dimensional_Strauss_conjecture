module

public import Strauss.High.Count
public import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Section 3.5. A subfamily of the already fixed correction, including duplicate spatial cubes. -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace Strauss.High.Grid

variable {n : ℕ} {L R : ℝ}

open scoped Classical

variable {p c : ℝ} {s : Finset (Index n)}

/-- The two terms need not have disjoint supports. -/
theorem power_sum {ι : Type*} (I : Finset ι) (a : ι → ℝ)
    (hp : 1 < p) (ha : ∀ i ∈ I, 0 ≤ a i) :
    ∑ i ∈ I, a i ^ p ≤ (∑ i ∈ I, a i) ^ p := by
  induction I using Finset.induction_on with
  | empty => simp [Real.zero_rpow (zero_lt_one.trans hp).ne']
  | @insert i I hI ih =>
    have hr : ∀ j ∈ I, 0 ≤ a j := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hI, Finset.sum_insert hI]
    exact (add_le_add (le_refl _) (ih hr)).trans
      (Real.add_rpow_le_rpow_add (ha i (Finset.mem_insert_self ..)) (Finset.sum_nonneg hr) hp.le)

/-- Keep an arbitrary subfamily, using the full sum on the right. -/
theorem subfamily_power {I : Finset (Index n)} (hI : I ⊆ s) (a : Index n → ℝ)
    (hp : 1 < p) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ I, a i ^ p ≤ (∑ i ∈ s, a i) ^ p :=
  (Finset.sum_le_sum_of_subset_of_nonneg hI (fun i hi _ =>
    Real.rpow_nonneg (ha i hi) p)).trans (power_sum s a hp ha)

theorem cube_inside {D B : Set (Space n)} {z : Fin n → ℤ} (hr : 0 < R)
    (hgap : 2 * Real.sqrt n * R < sInf (Set.image2 dist (closure D) Bᶜ))
    (hmeet : (D ∩ closedCube R z).Nonempty) : closedCube R z ⊆ B := by
  obtain ⟨x,hx,hz⟩ := hmeet
  have hbd : BddBelow (Set.image2 dist (closure D) Bᶜ) :=
    ⟨0,fun _ ⟨_,_,_,_,e⟩ => e ▸ dist_nonneg⟩
  intro y hy
  by_contra h
  have hxy : dist x y ∈ Set.image2 dist (closure D) Bᶜ :=
    ⟨x,subset_closure hx,y,h,rfl⟩
  exact (not_lt_of_ge (cube_dist hr.le hz hy)) (hgap.trans_le (csInf_le hbd hxy))

/-- If the selected indices are supported inside B, all of their contributions
are counted even when two of the core intervals meet at an endpoint. -/
theorem power_on {I : Finset (Index n)} {B : Set (Space n)}
    (hp : 1 < p) (a : Index n → Space n → ℝ)
    (ha : ∀ i ∈ s, ∀ x, 0 ≤ a i x)
    (hi : ∀ i ∈ s, Integrable (fun x => a i x ^ p))
    (hfull : Integrable (fun x => (∑ i ∈ s, a i x) ^ p))
    (hI : I ⊆ s) (hsupp : ∀ i ∈ I, ∀ x ∉ B, a i x = 0) :
    ∑ i ∈ I, (∫ x, a i x ^ p) ≤ ∫ x in B, (∑ i ∈ s, a i x) ^ p := by
  have h : ∀ i ∈ I, IntegrableOn (fun x => a i x ^ p) B volume :=
    fun i j => (hi i (hI j)).integrableOn
  calc
    _ = ∑ i ∈ I, ∫ x in B, a i x ^ p :=
      Finset.sum_congr rfl fun i j => (setIntegral_eq_integral_of_forall_compl_eq_zero
        (f := fun x => a i x ^ p) fun x hx => by
          rw [hsupp i j x hx, Real.zero_rpow (zero_lt_one.trans hp).ne']).symm
    _ = ∫ x in B, ∑ i ∈ I, a i x ^ p := (integral_finsetSum I h).symm
    _ ≤ _ := integral_mono (integrable_finsetSum I h) hfull.integrableOn
      (fun x => subfamily_power hI (fun i => a i x) hp fun i j => ha i j x)

set_option maxHeartbeats 500000 in
/-- Every D,B is tested with the same family and radius. No disjointness of core intervals. -/
theorem local_mass {F : Set (ℝ × Space n)} {t : ℝ} {f : Space n → ℝ} {ξ : Index n → ℝ}
    (hp : 1 < p) (hc : 0 ≤ c) (hL : 0 < L) (hr : 0 < R)
    (hs : (s : Set (Index n)) = selected F L R)
    (hf : Integrable f) (hn : ∀ x, 0 ≤ f x)
    (hosc : ∀ i ∈ s, t ∈ closedOuter L i.1 → ∀ x ∈ closedCube R i.2,
      ξ i ≤ f x ∧ f x ≤ 2 * ξ i)
    (a : Index n → Space n → ℝ)
    (ha : ∀ i ∈ s, ∀ x, 0 ≤ a i x)
    (hi : ∀ i ∈ s, Integrable (fun x => a i x ^ p))
    (hfull : Integrable (fun x => (∑ i ∈ s, a i x) ^ p))
    (hsupp : ∀ i ∈ s, ∀ x ∉ cube R i.2, a i x = 0)
    (hlow : ∀ i ∈ s, t ∈ core L i.1 → c * mass R ξ i ≤ ∫ x, a i x ^ p)
    (D B : Set (Space n)) (hD : ∀ x ∈ closure D, (t,x) ∈ F)
    (hgap : 2 * Real.sqrt n * R < sInf (Set.image2 dist (closure D) Bᶜ)) :
    c/2 * (∫ x in D, f x) ≤ ∫ x in B, (∑ i ∈ s, a i x) ^ p := by
  let I := s.filter (fun i => t ∈ core L i.1 ∧ (D ∩ closedCube R i.2).Nonempty)
  have sub : I ⊆ s := Finset.filter_subset _ _
  have cov (x) (hx : x ∈ D) : ∃ i ∈ I, x ∈ closedCube R i.2 := by
    obtain ⟨i,hi',ht,hx'⟩ := covers hL hr (hD x (subset_closure hx))
    have hsi : i ∈ (s : Set (Index n)) := hs.symm ▸ hi'
    exact ⟨i,Finset.mem_filter.mpr ⟨hsi,ht,x,hx,hx'⟩,hx'⟩
  have ht (i) (j : i ∈ I) := (Finset.mem_filter.mp j).2.1
  have hm := cover_mass (ξ := ξ) hf hn cov fun i j =>
    hosc i (sub j) (outer_closed _ _ (core_outer hL (ht i j)))
  have inside (i) (j : i ∈ I) := cube_inside hr hgap (Finset.mem_filter.mp j).2.2
  calc
    _ ≤ c/2 * (2 * ∑ i ∈ I, mass R ξ i) :=
      mul_le_mul_of_nonneg_left hm (div_nonneg hc (by norm_num))
    _ = ∑ i ∈ I, c * mass R ξ i := by rw [← Finset.mul_sum]; ring
    _ ≤ ∑ i ∈ I, ∫ x, a i x ^ p := Finset.sum_le_sum fun i j => hlow i (sub j) (ht i j)
    _ ≤ _ := power_on hp a ha hi hfull sub fun i j x hx => hsupp i (sub j) x
      (fun h => hx (inside i j (cube_subset _ _ h)))

end Strauss.High.Grid
end
