module

public import Strauss.Free.Symbols
public import Strauss.Free.Vendor.TauCeti.Algebra.BigOperators.Finset.BoundedOverlap
public import Strauss.Free.Vendor.TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Inhomogeneous

/-! The inhomogeneous partition of §5.1 in the same angular variable as (2.4). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter Topology Metric Set

namespace Strauss.Free
variable {n : ℕ}

/-- Use a scalar bump on the radius. Evenness of a general multidimensional
bump alone would not imply radiality. -/
def scalarCut : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The cutoff χ in the manuscript's frequency variable. -/
def chi (ζ : Space n) : ℝ := scalarCut ‖ζ‖

theorem chi_radial {ζ θ : Space n} (h : ‖ζ‖ = ‖θ‖) : chi ζ = chi θ := by
  rw [chi, chi, h]

theorem chi_one {ζ : Space n} (h : ‖ζ‖ ≤ 1) : chi ζ = 1 := by
  apply scalarCut.one_of_mem_closedBall
  simpa only [scalarCut, mem_closedBall, dist_zero_right, norm_norm] using h

theorem chi_zero {ζ : Space n} (h : 2 ≤ ‖ζ‖) : chi ζ = 0 := by
  apply scalarCut.zero_of_le_dist
  simpa only [scalarCut, dist_zero_right, norm_norm] using h

theorem contDiff_chi : ContDiff ℝ ∞ (chi (n := n)) := by
  refine contDiff_iff_contDiffAt.mpr fun ζ ↦ ?_
  by_cases hz : ζ = 0
  · subst ζ
    apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0 : Space n) one_pos] with y hy
    exact chi_one (mem_ball_zero_iff.mp hy).le
  exact scalarCut.contDiff.contDiffAt.comp ζ (contDiffAt_norm ℝ hz)

theorem compact_chi : HasCompactSupport (chi (n := n)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space n) 2)
  exact Function.support_subset_iff'.mpr fun _ h ↦ chi_zero (le_of_not_ge (by
    simpa only [mem_closedBall, dist_zero_right] using h))

/-- The symbol of the j-th piece, as a function of the Mathlib frequency η. -/
def piece (j : ℕ) (η : Space n) : ℝ :=
  scalarCut.inhomogeneousLittlewoodPaley j ‖xi η‖

theorem piece_zero (η : Space n) : piece 0 η = chi (xi η) := by
  rw [piece, ContDiffBump.inhomogeneousLittlewoodPaley_zero, chi]

theorem chi_dilate (j : ℕ) (ζ : Space n) :
    chi (((2 : ℝ) ^ j)⁻¹ • ζ) = scalarCut (((2 : ℝ) ^ j)⁻¹ • ‖ζ‖) := by
  rw [chi, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ((2 : ℝ) ^ j)⁻¹), smul_eq_mul]

theorem piece_succ (j : ℕ) (η : Space n) :
    piece (j + 1) η =
      chi (((2 : ℝ) ^ (j + 1))⁻¹ • xi η) - chi (((2 : ℝ) ^ j)⁻¹ • xi η) := by
  rw [piece, ContDiffBump.inhomogeneousLittlewoodPaley_succ_apply, chi_dilate, chi_dilate]

theorem piece_even (j : ℕ) (η : Space n) : piece j (-η) = piece j η := by
  simp only [piece, norm_xi, norm_neg]

theorem contDiff_piece (j : ℕ) : ContDiff ℝ ∞ (piece (n := n) j) := by
  have h : ContDiff ℝ ∞ (xi (n := n)) := by unfold xi; fun_prop
  cases j with
  | zero =>
    rw [show piece (n := n) 0 = chi ∘ xi from funext piece_zero]
    exact contDiff_chi.comp h
  | succ j =>
    rw [show piece (n := n) (j + 1) = _ from funext (piece_succ (n := n) j)]
    exact (contDiff_chi.comp (h.const_smul _)).sub (contDiff_chi.comp (h.const_smul _))

theorem sum_piece (N : ℕ) (η : Space n) :
    ∑ j ∈ Finset.range (N + 1), piece j η = chi (((2 : ℝ) ^ N)⁻¹ • xi η) := by
  rw [chi_dilate]
  exact scalarCut.sum_inhomogeneousLittlewoodPaley_range N ‖xi η‖

theorem hasSum_piece (η : Space n) : HasSum (fun j ↦ piece j η) 1 :=
  scalarCut.hasSum_inhomogeneousLittlewoodPaley ‖xi η‖

theorem abs_piece_le_one (j : ℕ) (η : Space n) : |piece j η| ≤ 1 :=
  scalarCut.abs_inhomogeneousLittlewoodPaley_le_one j ‖xi η‖

theorem piece_zero_high {j : ℕ} {η : Space n} (h : 2 ^ (j + 1) ≤ ‖xi η‖) :
    piece j η = 0 := by
  apply scalarCut.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm
  simpa only [scalarCut, norm_norm, pow_succ] using h

theorem piece_zero_low {j : ℕ} {η : Space n} (h : ‖xi η‖ ≤ 2 ^ j) :
    piece (j + 1) η = 0 := by
  apply scalarCut.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le
  change ‖‖xi η‖‖ ≤ 2 ^ j * 1
  rwa [norm_norm, mul_one]

theorem piece_separated {j k : ℕ} (h : j + 2 ≤ k ∨ k + 2 ≤ j) (η : Space n) :
    piece j η * piece k η = 0 :=
  scalarCut.inhomogeneousLittlewoodPaley_mul_eq_zero_of_add_two_le_or_add_two_le
    (by change (2 : ℝ) ≤ 2 * 1; norm_num) h ‖xi η‖


theorem continuous_norm_xi : Continuous (fun η : Space n ↦ ‖xi η‖) := by
  unfold xi
  fun_prop

theorem tsupport_piece_high (j : ℕ) :
    tsupport (piece (n := n) j) ⊆ {η | ‖xi η‖ ≤ 2 ^ (j + 1)} := by
  apply closure_minimal _ (isClosed_le continuous_norm_xi continuous_const)
  exact fun _ h ↦ (lt_of_not_ge fun hz ↦ h (piece_zero_high hz)).le

theorem tsupport_piece_succ (j : ℕ) :
    tsupport (piece (n := n) (j + 1)) ⊆ {η | 2 ^ j ≤ ‖xi η‖ ∧ ‖xi η‖ ≤ 2 ^ (j + 1 + 1)} := by
  have hl : tsupport (piece (n := n) (j + 1)) ⊆ {η | 2 ^ j ≤ ‖xi η‖} := by
    apply closure_minimal _ (isClosed_le continuous_const continuous_norm_xi)
    exact fun _ h ↦ (lt_of_not_ge fun hz ↦ h (piece_zero_low hz)).le
  exact fun _ hx ↦ ⟨hl hx, tsupport_piece_high _ hx⟩

theorem compact_piece (j : ℕ) : HasCompactSupport (piece (n := n) j) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Space n) (2 ^ (j + 1) / (2 * Real.pi)))
  intro η hη
  rw [mem_closedBall, dist_zero_right, le_div_iff₀ (by positivity), mul_comm, ← norm_xi]
  exact tsupport_piece_high j (subset_closure hη)

theorem piece_overlap (s : Finset ℕ) (η : Space n) :
    (s.filter fun j ↦ piece j η ≠ 0).card ≤ 4 := by
  exact le_trans (TauCeti.card_filter_ne_zero_le_of_mul_eq_zero
    (f := fun j ↦ piece j η) (L := 2) Nat.cast_injective
    (fun j k hjk ↦ piece_separated (.inl (by omega)) η) s) (by decide)

theorem sum_piece_sq_le (s : Finset ℕ) (η : Space n) :
    ∑ j ∈ s, (piece j η) ^ 2 ≤ 2 := by
  simpa using TauCeti.sum_sq_le_of_mul_eq_zero (f := fun j ↦ piece j η) (L := 2)
    Nat.cast_injective (fun j k hjk ↦ piece_separated (.inl (by omega)) η)
    (fun j ↦ abs_piece_le_one j η) s

theorem piece_vanish {N j : ℕ} {η : Space n} (hN : ‖xi η‖ ≤ 2 ^ N) (hj : N < j) :
    piece j η = 0 := by
  apply scalarCut.inhomogeneousLittlewoodPaley_eq_zero_of_lt_of_norm_le hj
  simpa only [scalarCut, norm_norm, mul_one] using hN

theorem sum_piece_eq_one {N : ℕ} {η : Space n} (hN : ‖xi η‖ ≤ 2 ^ N) :
    ∑ j ∈ Finset.range (N + 1), piece j η = 1 := by
  apply scalarCut.sum_inhomogeneousLittlewoodPaley_range_eq_one_of_norm_le
  simpa only [scalarCut, norm_norm, mul_one] using hN

/-- The underlying finite lower bound is the Cauchy–Schwarz estimate on
the nonzero pieces. The constant is chosen before the point and the truncation. -/
theorem one_le_mul_sum_piece_sq :
    ∃ L : ℕ, 0 < L ∧ ∀ N : ℕ, ∀ η : Space n, ‖xi η‖ ≤ 2 ^ N →
      1 ≤ (L : ℝ) * ∑ j ∈ Finset.range (N + 1), (piece j η) ^ 2 := by
  obtain ⟨L, hL, h⟩ := scalarCut.exists_one_le_mul_sum_sq_inhomogeneousLittlewoodPaley
  refine ⟨L, hL, fun N η hη ↦ h N ‖xi η‖ ?_⟩
  simpa only [scalarCut, norm_norm, mul_one] using hη

end Strauss.Free
