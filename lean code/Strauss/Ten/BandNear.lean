module

public import Strauss.Ten.BandNorm
public import Mathlib.Data.Int.Interval

/-! The eleven neighbouring indices in the near part of the L⁴ square. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


def nearSet (s : Finset ℤ) (j : ℤ) : Finset ℤ := s.filter (fun k ↦ |j-k| < 6)

theorem nearSet_card (s : Finset ℤ) (j : ℤ) : (nearSet s j).card ≤ 11 := by
  have h : nearSet s j ⊆ Finset.Icc (j-5) (j+5) := by
    intro k hk
    have := abs_lt.mp (Finset.mem_filter.mp hk).2
    rw [Finset.mem_Icc]
    omega
  refine (Finset.card_le_card h).trans ?_
  rw [Int.card_Icc]
  omega

theorem near_sum_swap (s : Finset ℤ) (b : ℤ → ℝ) :
    (∑ j ∈ s, ∑ k ∈ nearSet s j, b k) = ∑ j ∈ s, ∑ _k ∈ nearSet s j, b j := by
  simp only [nearSet,Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [abs_sub_comm]

theorem near_average (s : Finset ℤ) (b : ℤ → ℝ) (hb : ∀ j, 0 ≤ b j) :
    (∑ j ∈ s, ∑ k ∈ nearSet s j, (b j + b k)/2) ≤ 11 * ∑ j ∈ s, b j := by
  simp_rw [← Finset.sum_div,Finset.sum_add_distrib]
  rw [near_sum_swap,add_self_div_two,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast nearSet_card s j) (hb j)

def bandSq (s : Finset ℤ) (a : ℤ → Schwartz10) := ∑ j ∈ s, fourthNorm (a j) ^ 2

theorem bandSq_nonneg (s : Finset ℤ) (a : ℤ → Schwartz10) : 0 ≤ bandSq s a :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem bandSq_mono {t s : Finset ℤ} (ht : t ⊆ s) (a : ℤ → Schwartz10) :
    bandSq t a ≤ bandSq s a :=
  Finset.sum_le_sum_of_subset_of_nonneg ht fun _ _ _ ↦ sq_nonneg _

def nearSum (s : Finset ℤ) (a : ℤ → Schwartz10) :=
  ∑ j ∈ s, ∑ k ∈ nearSet s j, schwartzProduct (a j) (a k)

theorem nearSum_bound (s : Finset ℤ) (a : ℤ → Schwartz10) :
    secondNorm (nearSum s a) ≤ 11 * bandSq s a := by
  unfold nearSum bandSq
  refine (secondNorm_sum_le s _).trans (le_trans ?_
    (near_average s (fun j ↦ fourthNorm (a j)^2) (fun _ ↦ sq_nonneg _)))
  exact Finset.sum_le_sum fun j _ ↦ (secondNorm_sum_le (nearSet s j) _).trans
    (Finset.sum_le_sum fun k _ ↦ band_product_half (a j) (a k))

end Strauss.Ten
