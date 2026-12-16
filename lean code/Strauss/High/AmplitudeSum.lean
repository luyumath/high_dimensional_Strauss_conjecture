module

public import Strauss.High.CutSpectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Linear combinations of the two cutoff spectra. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open scoped SchwartzMap FourierTransform RealInnerProductSpace
variable {n k m₀ j D : ℕ} {ρ N A B : ℝ} {F : 𝓢(Space n, ℂ)}


theorem RayBounds.linear {a b : sphere (0 : Space n) 1 → ℝ → ℂ} {C : ℝ}
    (ha : RayBounds k A a) (hb : RayBounds k B b) {c d : ℂ} (hc : ‖c‖ * A + ‖d‖ * B ≤ C) :
    RayBounds k C (fun y r => c * a y r + d * b y r) := by
  intro y
  obtain ⟨h₁, hs, hu⟩ := ha y
  obtain ⟨h₂, ht, hv⟩ := hb y
  have hf : ContDiff ℝ ∞ (fun r => c * a y r) := contDiff_const.mul h₁
  have hg : ContDiff ℝ ∞ (fun r => d * b y r) := contDiff_const.mul h₂
  refine ⟨hf.add hg, ?_, ?_⟩
  · have hs' := PaleyWiener.tsupport_subset_Icc_iff_isSupportedOnIcc.mp hs
    have ht' := PaleyWiener.tsupport_subset_Icc_iff_isSupportedOnIcc.mp ht
    exact PaleyWiener.tsupport_subset_Icc_iff_isSupportedOnIcc.mpr
      ((hs'.smul c).add (ht'.smul d))
  · intro j hj ρ hρ
    change ‖iteratedDeriv j ((fun r => c * a y r) + (fun r => d * b y r)) ρ‖ ≤ C
    rw [iteratedDeriv_add (n := j) (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp)),
      iteratedDeriv_const_mul (n := j) _ (h₁.contDiffAt.of_le (by simp)),
      iteratedDeriv_const_mul (n := j) _ (h₂.contDiffAt.of_le (by simp))]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hu j hj ρ hρ) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hv j hj ρ hρ) (norm_nonneg _))).trans hc

theorem pow_dimension_pred (hn : 1 ≤ n) (N : ℝ) : N^(n-1) = N^(2*m n) := by
  have he : 2*m n = ((n-1 : ℕ):ℝ) := by
    unfold m
    rw [Nat.cast_sub hn, Nat.cast_one]
    ring
  rw [he, Real.rpow_natCast]

end Strauss.High.Grid
end
