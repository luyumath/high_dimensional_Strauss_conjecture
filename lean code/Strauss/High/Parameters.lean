module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Logic.Function.Iterate

/-! The recursive choice in the separation lemma of Section 4.1. -/

@[expose] public section
noncomputable section

open Set

namespace Strauss.High

variable {A : ℝ} {d : Ioc (0 : ℝ) 1 → ℝ}

/-- The parameter stays in (0,1]; its second bound controls the next distance. -/
def nextParameter (hA : 0 < A) (hd : ∀ s, 0 < d s) (s : Ioc (0 : ℝ) 1) :
    Ioc (0 : ℝ) 1 :=
  ⟨min ((s : ℝ) / 2) (Real.sqrt (d s / (2 * A))),
    lt_min (half_pos s.property.1) (Real.sqrt_pos.mpr (div_pos (hd s) (mul_pos zero_lt_two hA))),
    (min_le_left _ _).trans ((half_le_self s.property.1.le).trans s.property.2)⟩

theorem nextParameter_half (hA : 0 < A) (hd : ∀ s, 0 < d s) (s : Ioc (0 : ℝ) 1) :
    A * (nextParameter hA hd s : ℝ) ^ 2 ≤ d s / 2 :=
  have hb : (nextParameter hA hd s : ℝ) ≤ Real.sqrt (d s / (2 * A)) := min_le_right _ _
  calc
    A * (nextParameter hA hd s : ℝ) ^ 2 ≤ A * Real.sqrt (d s / (2 * A)) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (nextParameter hA hd s).property.1.le hb 2) hA.le
    _ = A * (d s / (2 * A)) :=
      congrArg (A * ·) (Real.sq_sqrt (div_pos (hd s) (mul_pos zero_lt_two hA)).le)
    _ = d s / 2 := by rw [div_mul_eq_div_div, mul_div_cancel₀ _ hA.ne']

/-- The specific sequence starting at σ₀ = 1 in the proof of the separation lemma. -/
def parameters (hA : 0 < A) (hd : ∀ s, 0 < d s) (j : ℕ) : Ioc (0 : ℝ) 1 :=
  (nextParameter hA hd)^[j] ⟨1, zero_lt_one, le_rfl⟩

theorem parameters_zero (hA : 0 < A) (hd : ∀ s, 0 < d s) :
    (parameters hA hd 0 : ℝ) = 1 := rfl

theorem parameters_succ (hA : 0 < A) (hd : ∀ s, 0 < d s) (j : ℕ) :
    parameters hA hd (j + 1) = nextParameter hA hd (parameters hA hd j) :=
  Function.iterate_succ_apply' _ _ _

theorem distance_halves (hA : 0 < A) (hd : ∀ s, 0 < d s)
    (hb : ∀ s, d s ≤ A * (s : ℝ) ^ 2) (j : ℕ) :
    0 < d (parameters hA hd (j + 1)) ∧
    d (parameters hA hd (j + 1)) ≤ d (parameters hA hd j) / 2 :=
  ⟨hd _, by
    rw [parameters_succ]
    exact (hb _).trans (nextParameter_half hA hd _)⟩

theorem strictAnti_distance (hA : 0 < A) (hd : ∀ s, 0 < d s)
    (hb : ∀ s, d s ≤ A * (s : ℝ) ^ 2) :
    StrictAnti (fun j => d (parameters hA hd j)) :=
  strictAnti_nat_of_succ_lt fun j =>
    (distance_halves hA hd hb j).2.trans_lt (half_lt_self (hd _))

end Strauss.High
end
