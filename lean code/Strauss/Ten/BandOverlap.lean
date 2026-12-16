module

public import Strauss.Ten.BandOperator
public import Mathlib.Algebra.Order.Chebyshev

/-! Finite overlap and the L² endpoint in 5.A8, also for the wide product annuli. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


theorem dyad_strict : StrictMono dyad := fun _ _ h ↦ zpow_lt_zpow_right₀ one_lt_two h

theorem shell_mono (j : ℤ) {v w : ℤ} (h : v ≤ w) : shell j v ⊆ shell j w :=
  fun _ hx ↦ ⟨(dyad_mono (by omega)).trans hx.1, hx.2.trans (dyad_mono (by omega))⟩

theorem shell_overlap {η : Space 10} {v : ℤ → ℂ}
    (hv : ∀ j, v j ≠ 0 → η ∈ shell j 3) (s : Finset ℤ) :
    (s.filter fun j ↦ v j ≠ 0).card ≤ 7 := by
  refine TauCeti.card_filter_ne_zero_le_of_mul_eq_zero (e := id)
    Function.injective_id (L := 7) (fun j k h ↦ ?_) s
  by_contra hn
  obtain ⟨hj,hk⟩ := not_or.mp (mt mul_eq_zero.mpr hn)
  have hlt : j + 3 < k - 3 := by change j + (7:ℕ) ≤ k at h; omega
  exact (dyad_strict hlt).not_ge ((hv k hk).1.trans (hv j hj).2)

theorem sum_sq_shell {η : Space 10} {v : ℤ → ℂ}
    (hv : ∀ j, v j ≠ 0 → η ∈ shell j 3) (s : Finset ℤ) :
    ‖∑ j ∈ s, v j‖ ^ 2 ≤ 7 * ∑ j ∈ s, ‖v j‖ ^ 2 := by
  let t := s.filter fun j ↦ v j ≠ 0
  have ht : (t.card : ℝ) ≤ 7 := by exact_mod_cast shell_overlap hv s
  have he : ∑ j ∈ t, v j = ∑ j ∈ s, v j := Finset.sum_filter_of_ne fun _ _ h ↦ h
  rw [← he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le t v) 2).trans
    (sq_sum_le_card_mul_sum_sq.trans ?_)
  exact mul_le_mul ht (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ s)
    (fun _ _ _ ↦ sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)

def Located (j w : ℤ) (f : L2 10) : Prop :=
  ∀ᵐ η ∂volume, 𝓕 f η ≠ 0 → η ∈ shell j w

theorem l2_sq_freq (f : L2 10) :
    ‖f‖^2 = ∫ η, ‖𝓕 f η‖^2 := by
  rw [← Lp.norm_sq_eq_integral_norm_sq,Lp.norm_fourier_eq]

theorem integrable_sq_two (f : L2 10) : Integrable (fun η ↦ ‖f η‖^2) volume :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)

theorem almost_orthogonal {g : ℤ → L2 10} (hg : ∀ j, Located j 3 (g j)) (s : Finset ℤ) :
    ‖∑ j ∈ s, g j‖^2 ≤ 7 * ∑ j ∈ s, ‖g j‖^2 := by
  have hI (j : ℤ) (_ : j ∈ s) := integrable_sq_two (𝓕 (g j))
  simp_rw [l2_sq_freq]
  rw [fourier_sum,← integral_finsetSum s hI,← integral_const_mul]
  apply integral_mono_ae (integrable_sq_two _) ((integrable_finsetSum s hI).const_mul _)
  have hAll : ∀ᵐ η ∂volume, ∀ j, 𝓕 (g j) η ≠ 0 → η ∈ shell j 3 := ae_all_iff.mpr hg
  filter_upwards [hAll,Lp.coeFn_finsetSum s (fun j ↦ (𝓕 (g j) : L2 10))] with η hη he
  rw [he,Finset.sum_apply]
  exact sum_sq_shell (v := fun j ↦ 𝓕 (g j) η) hη s

theorem qLp_located (j : ℤ) (f : L2 10) : Located j 2 (qLp ENNReal.ofNat_ne_top j f) := by
  filter_upwards [qLp_fourier j f] with η hη
  intro h
  have hn : qSymbol j η ≠ 0 := fun hz ↦ h (hη.trans (by simp [hz]))
  exact qSymbol_support j (subset_closure hn)

theorem band_two (s : Finset ℤ) (f : ℤ → L2 10) :
    ‖∑ j ∈ s, qLp ENNReal.ofNat_ne_top j (f j)‖ ^ 2 ≤
      7 * qCost ^ 2 * ∑ j ∈ s, ‖f j‖ ^ 2 := by
  refine (almost_orthogonal (g := fun j ↦ qLp ENNReal.ofNat_ne_top j (f j)) (fun j ↦
    (qLp_located j (f j)).mono fun _ h h' ↦ shell_mono j (by norm_num) (h h')) s).trans ?_
  rw [mul_assoc,Finset.mul_sum _ _ (qCost ^ 2)]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
    (pow_le_pow_left₀ (norm_nonneg _) (qLp_bound _ j (f j)) 2).trans_eq (mul_pow _ _ _))
    (by norm_num)

end Strauss.Ten
