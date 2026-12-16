module

public import Strauss.High.Mesh
public import Strauss.High.Reuse.Overlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Spatial mass of one cylinder and the two sums at a fixed time in Section 3.4. -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace Strauss.High.Grid

variable {n : ℕ} {L R : ℝ}

open scoped Classical

def active (s : Finset (Index n)) (L t : ℝ) :=
  s.filter (fun i => t ∈ outer L i.1)

def middle (s : Finset (Index n)) (L t : ℝ) :=
  s.filter (fun i => t ∈ core L i.1)

def mass (R : ℝ) (ξ : Index n → ℝ) (i : Index n) :=
  ξ i * volume.real (cube R i.2)

variable {s : Finset (Index n)} {t : ℝ} {f : Space n → ℝ} {ξ : Index n → ℝ}

theorem box_mass (hf : Integrable f) {i : Index n}
    (hc : ∀ x ∈ cube R i.2, ξ i ≤ f x ∧ f x ≤ 2 * ξ i) :
    mass R ξ i ≤ ∫ x in cube R i.2, f x ∧
    (∫ x in cube R i.2, f x) ≤ 2 * mass R ξ i := by
  have hm := (cube_open R i.2).measurableSet
  have hfin : volume (cube R i.2) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (cube_subset R i.2))
      (cube_compact R i.2).measure_lt_top).ne
  have lo := setIntegral_mono_on (integrableOn_const (C := ξ i) hfin)
    hf.integrableOn hm (fun x hx => (hc x hx).1)
  have hi := setIntegral_mono_on hf.integrableOn
    (integrableOn_const (C := 2 * ξ i) hfin) hm (fun x hx => (hc x hx).2)
  rw [setIntegral_const, smul_eq_mul] at lo hi
  unfold mass
  exact ⟨(mul_comm _ _).trans_le lo, hi.trans_eq (by ring)⟩

theorem count_upper (hL : 0 < L) (hR : 0 < R) (hf : Integrable f) (hn : ∀ x, 0 ≤ f x)
    (hc : ∀ i ∈ s, t ∈ closedOuter L i.1 → ∀ x ∈ closedCube R i.2,
      ξ i ≤ f x ∧ f x ≤ 2 * ξ i) :
    ∑ i ∈ active s L t, mass R ξ i ≤ 3 * ∫ x, f x := by
  have card : ∀ᵐ x ∂volume, ((active s L t).filter fun i => x ∈ cube R i.2).card ≤ 3 :=
    Filter.Eventually.of_forall fun x => by
      rw [active,Finset.filter_filter]
      exact overlap hL hR s t x
  calc
    _ ≤ ∑ i ∈ active s L t, ∫ x in cube R i.2, f x :=
      Finset.sum_le_sum fun i hi =>
        have h := Finset.mem_filter.mp hi
        (box_mass hf (i := i) (ξ := ξ) (R := R) fun x hx =>
          hc i h.1 (outer_closed L i.1 h.2) x (cube_subset _ _ hx)).1
    _ ≤ _ := by
      simpa only [Nat.cast_ofNat] using
        Reuse.sum_setIntegral_le_of_card_filter_le hf (Filter.Eventually.of_forall hn)
          (active s L t) (fun i => cube R i.2)
          (fun i _ => (cube_open R i.2).measurableSet) 3 card

set_option maxHeartbeats 500000 in
/-- This version also applies to the subfamily meeting the smaller ball in Section 3.5. -/
theorem cover_mass {D : Set (Space n)} (hf : Integrable f) (hn : ∀ x, 0 ≤ f x)
    (hcov : ∀ x ∈ D, ∃ i ∈ s, x ∈ closedCube R i.2)
    (hc : ∀ i ∈ s, ∀ x ∈ closedCube R i.2, ξ i ≤ f x ∧ f x ≤ 2 * ξ i) :
    (∫ x in D, f x) ≤ 2 * ∑ i ∈ s, mass R ξ i := by
  have sub : D ⊆ ⋃ i ∈ s, closedCube R i.2 :=
    fun x hx =>
      let ⟨i,hi,hi'⟩ := hcov x hx
      Set.mem_iUnion₂.mpr ⟨i,hi,hi'⟩
  calc
    _ ≤ ∑ i ∈ s, ∫ x in closedCube R i.2, f x :=
      Reuse.setIntegral_le_sum_setIntegral_of_subset_biUnion
        (μ := volume) (f := f) (s := D) (I := s) (t := fun i => closedCube R i.2) sub (fun _ _ => hf.integrableOn)
        (Filter.Eventually.of_forall hn)
    _ = ∑ i ∈ s, ∫ x in cube R i.2, f x :=
      Finset.sum_congr rfl fun i _ => setIntegral_congr_set (f := f) (cube_ae R i.2).symm
    _ ≤ ∑ i ∈ s, 2 * mass R ξ i := Finset.sum_le_sum fun i hi =>
      (box_mass hf (i := i) (ξ := ξ) (R := R) fun x hx => hc i hi x (cube_subset _ _ hx)).2
    _ = _ := (Finset.mul_sum ..).symm

theorem count_lower {F : Set (ℝ × Space n)} (hL : 0 < L) (hR : 0 < R)
    (hs : (s : Set (Index n)) = selected F L R) (hf : Integrable f) (hn : ∀ x, 0 ≤ f x)
    (hc : ∀ i ∈ s, t ∈ closedOuter L i.1 → ∀ x ∈ closedCube R i.2,
      ξ i ≤ f x ∧ f x ≤ 2 * ξ i) :
    (1 / 2 : ℝ) * (∫ x in {x | (t,x) ∈ F}, f x) ≤ ∑ i ∈ middle s L t, mass R ξ i := by
  have hcov (x : Space n) (hx : (t,x) ∈ F) :
      ∃ i ∈ middle s L t, x ∈ closedCube R i.2 := by
    obtain ⟨i,hi,ht,hx'⟩ := covers hL hR hx
    exact ⟨i,Finset.mem_filter.mpr ⟨show i ∈ (s : Set (Index n)) by rw [hs]; exact hi, ht⟩,hx'⟩
  have h := cover_mass (D := {x | (t,x) ∈ F}) (ξ := ξ) hf hn hcov fun i hi =>
    have h' := Finset.mem_filter.mp hi
    hc i h'.1 (outer_closed _ _ (core_outer hL h'.2))
  linarith only [h]

end Strauss.High.Grid
end
