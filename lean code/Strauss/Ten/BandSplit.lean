module

public import Strauss.Ten.BandNear

/-! Finite partial sums, their attained maximum, and the near and separated pairs of 5.A8. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


theorem partialBand_max (s : Finset ℤ) (a : ℤ → Schwartz10) :
    ∃ m : ℤ, ∀ k, fourthNorm (partialBand s a k) ≤ fourthNorm (partialBand s a m) := by
  classical
  let T := s.powerset.filter (fun t ↦ ∃ m, lowerSet s m = t)
  have hT (m : ℤ) : lowerSet s m ∈ T :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ s),m,rfl⟩
  obtain ⟨t,ht,hmax⟩ := T.exists_max_image (fun t ↦ fourthNorm (∑ j ∈ t, a j)) ⟨_,hT 0⟩
  obtain ⟨m,rfl⟩ := (Finset.mem_filter.mp ht).2
  exact ⟨m,fun k ↦ hmax _ (hT k)⟩

theorem partialBand_all (s : Finset ℤ) (a : ℤ → Schwartz10) :
    ∃ m : ℤ, partialBand s a m = ∑ j ∈ s, a j := by
  rcases s.eq_empty_or_nonempty with h|h
  · exact ⟨0,by simp [partialBand,lowerSet,h]⟩
  · refine ⟨s.max' h,?_⟩
    rw [partialBand,lowerSet,Finset.filter_true_of_mem (fun j hj ↦ s.le_max' j hj)]

theorem partialBand_lower {m j : ℤ} (hj : j ≤ m) (s : Finset ℤ) (a : ℤ → Schwartz10) :
    partialBand (lowerSet s m) a (j-6) = partialBand s a (j-6) := by
  unfold partialBand
  apply Finset.sum_congr _ (fun _ _ ↦ rfl)
  ext k
  simp only [lowerSet,Finset.mem_filter]
  exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,by have := h.2; omega⟩,h.2⟩⟩

theorem schwartzProduct_comm (f g : Schwartz10) :
    schwartzProduct f g = schwartzProduct g f := by
  ext x
  rw [schwartzProduct_apply,schwartzProduct_apply,mul_comm]

theorem split_pair (a : ℤ → Schwartz10) (j k : ℤ) :
    schwartzProduct (a j) (a k) =
      (if |j-k| < 6 then schwartzProduct (a j) (a k) else 0) +
      (if k ≤ j-6 then schwartzProduct (a j) (a k) else 0) +
      (if j ≤ k-6 then schwartzProduct (a k) (a j) else 0) := by
  simp only [abs_lt]
  split_ifs <;> first | omega | simp only [add_zero, zero_add,schwartzProduct_comm]

theorem split_square (s : Finset ℤ) (a : ℤ → Schwartz10) :
    schwartzProduct (∑ j ∈ s, a j) (∑ j ∈ s, a j) =
      nearSum s a + (∑ j ∈ s, farBand s a j) + ∑ j ∈ s, farBand s a j := by
  rw [map_sum schwartzProduct,sum_apply]
  simp_rw [map_sum]
  conv_lhs => enter [2,j,2,k]; rw [split_pair a j k]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j k ↦
    if j ≤ k-6 then schwartzProduct (a k) (a j) else 0)]
  simp only [nearSum,farBand,partialBand,map_sum]
  simp only [nearSet,lowerSet,Finset.sum_filter]

theorem partialBand_split (s : Finset ℤ) (a : ℤ → Schwartz10) (m : ℤ) :
    schwartzProduct (partialBand s a m) (partialBand s a m) =
      nearSum (lowerSet s m) a + (∑ j ∈ lowerSet s m, farBand s a j) +
        ∑ j ∈ lowerSet s m, farBand s a j := by
  have he : (∑ j ∈ lowerSet s m, farBand (lowerSet s m) a j) =
      ∑ j ∈ lowerSet s m, farBand s a j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [farBand,farBand,partialBand_lower (Finset.mem_filter.mp hj).2]
  exact (split_square (lowerSet s m) a).trans (by rw [he])

end Strauss.Ten
