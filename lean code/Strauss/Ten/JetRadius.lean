module

public import Strauss.Ten.ScalarBase

/-! Lemma 5.A5(1). Choice of radius at a fixed point, including the minimizing index. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Finset

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {w : ℝ → ℝ} {x A R : ℝ} {j m : ℕ} {a : ℕ → ℝ}

def jetCoeff (w : ℝ → ℝ) (x : ℝ) (j : ℕ) : ℝ :=
  iteratedDeriv j w x / (j.factorial : ℝ)

def jetSize (w : ℝ → ℝ) (x : ℝ) (j : ℕ) : ℝ := |jetCoeff w x j|

theorem jetSize_eq (w : ℝ → ℝ) (x : ℝ) (j : ℕ) :
    jetSize w x j = |iteratedDeriv j w x| / (j.factorial : ℝ) := by
  rw [jetSize, jetCoeff, abs_div, abs_of_nonneg (Nat.cast_nonneg j.factorial : (0:ℝ) ≤ _)]

theorem jetSize_nonneg (w : ℝ → ℝ) (x : ℝ) (j : ℕ) : 0 ≤ jetSize w x j :=
  abs_nonneg _

theorem jetSize_le (w : ℝ → ℝ) (x : ℝ) (j : ℕ) :
    jetSize w x j ≤ |iteratedDeriv j w x| := by
  rw [jetSize_eq]
  exact div_le_self (abs_nonneg _) (Nat.one_le_cast.mpr (Nat.factorial_pos j))

def rootScale (A : ℝ) (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  (A / a j) ^ (1 / (j : ℝ))

theorem rootScale_pos (hA : 0 < A) (ha : 0 < a j) : 0 < rootScale A a j :=
  Real.rpow_pos_of_pos (div_pos hA ha) _

theorem rootScale_pow (hA : 0 < A) (hj : 1 ≤ j) (ha : 0 < a j) :
    a j * rootScale A a j ^ j = A := by
  rw [rootScale, one_div, Real.rpow_inv_natCast_pow (div_pos hA ha).le
    (Nat.one_le_iff_ne_zero.mp hj), mul_div_cancel₀ _ ha.ne']

def jetBound (m : ℕ) (A : ℝ) (a : ℕ → ℝ) (R : ℝ) : Prop :=
  ∀ j ∈ Icc 1 m, a j * (16*R) ^ j ≤ A

theorem jetRadius (hA : 0 < A) (ha : ∀ j, 0 ≤ a j)
    (hex : ∃ j ∈ Icc 1 m, 0 < a j) :
    ∃ R : ℝ, 0 < R ∧ jetBound m A a R ∧
      ∃ i ∈ Icc 1 m, 0 < a i ∧ R = 1/16 * rootScale A a i ∧
        (∀ j ∈ Icc 1 m, 0 < a j → rootScale A a i ≤ rootScale A a j) ∧
        a i * (16*R) ^ i = A := by
  let S := (Icc 1 m).filter fun j ↦ 0 < a j
  have hS : S.Nonempty := by
    obtain ⟨j,hj,h⟩ := hex
    exact ⟨j, mem_filter.mpr ⟨hj, h⟩⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image S (rootScale A a) hS
  obtain ⟨hi',hai⟩ := mem_filter.mp hi
  have hr := rootScale_pos hA hai
  let R := 1/16 * rootScale A a i
  have he : 16*R = rootScale A a i := by dsimp [R]; ring
  refine ⟨R, by unfold R; positivity, ?_, i, hi', hai, rfl,
    fun j hj h ↦ hmin j (mem_filter.mpr ⟨hj,h⟩), ?_⟩
  · intro j hj
    rw [he]
    rcases (ha j).eq_or_lt with hz | h
    · rw [← hz, zero_mul]
      exact hA.le
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr.le (hmin j (mem_filter.mpr ⟨hj,h⟩)) j) h.le).trans_eq
        (rootScale_pow hA (mem_Icc.mp hj).1 h)
  · rw [he, rootScale_pow hA (mem_Icc.mp hi').1 hai]

end Strauss.Ten
