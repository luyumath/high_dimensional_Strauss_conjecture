module

public import Strauss.Free.Cutoff
public import Strauss.Free.Weight

/-! Pointwise square bounds for the inhomogeneous partition at the start of §5.1. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Finset

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

/-- Weight on block j, including the low frequency block. -/
def dyadic (σ : ℝ) (j : ℕ) : ℝ := (2 : ℝ) ^ (σ * j)

theorem dyadic_pos (σ : ℝ) (j : ℕ) : 0 < dyadic σ j := by
  unfold dyadic
  positivity

theorem dyadic_eq (σ : ℝ) (j : ℕ) : dyadic σ j = ((2 : ℝ) ^ j) ^ σ := by
  rw [dyadic, mul_comm, Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]

theorem dyadic_sq (σ : ℝ) (j : ℕ) : dyadic σ j ^ 2 = (2 : ℝ) ^ (2 * σ * j) := by
  rw [sq, dyadic, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), two_mul, add_mul]

theorem dyadic_neg (σ : ℝ) (j : ℕ) : dyadic (-σ) j = (dyadic σ j)⁻¹ := by
  rw [dyadic, neg_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), dyadic]

theorem weight_le_dyadic (σ : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ j : ℕ, ∀ η : Space n, piece j η ≠ 0 →
      weight σ η ≤ A * dyadic σ j := by
  obtain ⟨a, _, ha⟩ :=
    scalarCut.exists_one_add_norm_sq_rpow_le_of_mem_tsupport_inhomogeneousLittlewoodPaley σ
  refine ⟨max 1 a, lt_max_of_lt_left one_pos, fun j η hη ↦ ?_⟩
  have ht := ha j ‖xi η‖ (subset_tsupport _ hη)
  rw [norm_norm, ← dyadic_eq] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (dyadic_pos σ j).le)

theorem dyadic_le_weight (σ : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, ∀ η : Space n, piece j η ≠ 0 →
      dyadic σ j ≤ B * weight σ η := by
  obtain ⟨B, hB, hb⟩ := weight_le_dyadic (n := n) (-σ)
  refine ⟨B, hB, fun j η hη ↦ ?_⟩
  have h := hb j η hη
  rw [weight_neg, dyadic_neg, ← div_eq_mul_inv, ← one_div,
    div_le_div_iff₀ (weight_pos _ _) (dyadic_pos _ _), one_mul] at h
  exact h

/-- For each fixed point the infinite sum is eventually a finite sum. -/
theorem tsum_piece_truncate {η : Space n} {N : ℕ} (hN : ‖xi η‖ ≤ 2 ^ N) (σ : ℝ) :
    ∑' j, dyadic σ j ^ 2 * piece j η ^ 2 =
      ∑ j ∈ range (N + 1), dyadic σ j ^ 2 * piece j η ^ 2 := by
  apply tsum_eq_sum
  intro j hj
  rw [piece_vanish hN (by simpa [mem_range] using hj)]
  ring

theorem summable_piece_sq (σ : ℝ) (η : Space n) :
    Summable (fun j ↦ dyadic σ j ^ 2 * piece j η ^ 2) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖xi η‖ one_lt_two
  apply summable_of_ne_finset_zero (s := range (N + 1))
  intro j hj
  rw [piece_vanish hN.le (by simpa [mem_range] using hj)]
  ring

theorem weighted_piece_upper (σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℕ) (η : Space n),
      ∑ j ∈ s, dyadic σ j ^ 2 * piece j η ^ 2 ≤ C * weight σ η ^ 2 := by
  obtain ⟨B, hB, hb⟩ := dyadic_le_weight (n := n) σ
  refine ⟨2 * B ^ 2, by positivity, fun s η ↦ ?_⟩
  calc
    _ ≤ ∑ j ∈ s, (B * weight σ η) ^ 2 * piece j η ^ 2 := by
      refine sum_le_sum fun j _ ↦ ?_
      by_cases hj : piece j η = 0
      · simp [hj]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (dyadic_pos _ _).le
        (hb j η hj) 2) (sq_nonneg _)
    _ = (B * weight σ η) ^ 2 * ∑ j ∈ s, piece j η ^ 2 := (mul_sum _ _ _).symm
    _ ≤ (B * weight σ η) ^ 2 * 2 := mul_le_mul_of_nonneg_left (sum_piece_sq_le _ _) (sq_nonneg _)
    _ = _ := by ring

theorem weighted_piece_lower (σ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ η : Space n,
      c * weight σ η ^ 2 ≤ ∑' j, dyadic σ j ^ 2 * piece j η ^ 2 := by
  obtain ⟨A, hA, ha⟩ := weight_le_dyadic (n := n) σ
  obtain ⟨L, hL, hl⟩ := one_le_mul_sum_piece_sq (n := n)
  have hLA : 0 < (L : ℝ) * A ^ 2 := by positivity
  refine ⟨_, inv_pos.mpr hLA, fun η ↦ ?_⟩
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖xi η‖ one_lt_two
  rw [tsum_piece_truncate hN.le, inv_mul_le_iff₀ hLA]
  calc
    _ ≤ weight σ η ^ 2 * ((L : ℝ) * ∑ j ∈ range (N + 1), piece j η ^ 2) :=
      le_mul_of_one_le_right (sq_nonneg _) (hl N η hN.le)
    _ = L * ∑ j ∈ range (N + 1), weight σ η ^ 2 * piece j η ^ 2 := by
      rw [← mul_sum]
      ring
    _ ≤ L * ∑ j ∈ range (N + 1), A ^ 2 * (dyadic σ j ^ 2 * piece j η ^ 2) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg _)
      by_cases hj : piece j η = 0
      · simp [hj]
      rw [← mul_assoc, ← mul_pow A]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (weight_pos _ _).le (ha j η hj) 2) (sq_nonneg _)
    _ = _ := by rw [← mul_sum, ← mul_assoc]

/-- The two constants are chosen independently of frequency. -/
theorem weighted_partition (σ : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ η : Space n,
      c * weight σ η ^ 2 ≤ ∑' j : ℕ, (2 : ℝ) ^ (2 * σ * j) * piece j η ^ 2 ∧
      (∑' j : ℕ, (2 : ℝ) ^ (2 * σ * j) * piece j η ^ 2) ≤ C * weight σ η ^ 2 := by
  obtain ⟨c, hc, hl⟩ := weighted_piece_lower (n := n) σ
  obtain ⟨C, hC, hu⟩ := weighted_piece_upper (n := n) σ
  refine ⟨c, C, hc, hC, fun η ↦ ?_⟩
  simp_rw [← dyadic_sq]
  refine ⟨hl η, ?_⟩
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖xi η‖ one_lt_two
  rw [tsum_piece_truncate hN.le]
  exact hu _ η

end Strauss.Ten
