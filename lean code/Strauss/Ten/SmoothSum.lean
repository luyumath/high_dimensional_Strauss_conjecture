module

public import Strauss.Ten.SmoothBlock

/-! Pointwise reconstruction of the differentiated Schwartz series in Lemma 5.A3 (1). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter Topology
open scoped LineDeriv

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {k : ℕ}

theorem fourier_smoothBlock_deriv (m : Fin k → Space n) (j : ℕ)
    (u : 𝓢(Space n, ℂ)) (η : Space n) :
    𝓕 (∂^{m} (smoothBlock j u)) η = (piece j η : ℂ) * 𝓕 (∂^{m} u) η := by
  rw [SchwartzMap.fourier_iteratedLineDerivOp_apply,
    SchwartzMap.fourier_iteratedLineDerivOp_apply, fourier_smoothBlock,
    smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem fourier_sum_smoothBlock_deriv (m : Fin k → Space n) (N : ℕ)
    (u : 𝓢(Space n, ℂ)) (η : Space n) :
    𝓕 (∑ j ∈ Finset.range (N + 1), ∂^{m} (smoothBlock j u)) η =
      (∑ j ∈ Finset.range (N + 1), piece j η : ℝ) * 𝓕 (∂^{m} u) η := by
  rw [fourier_sum, sum_apply, Complex.ofReal_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ fourier_smoothBlock_deriv m j u η

theorem sum_piece_abs_le (N : ℕ) (η : Space n) :
    |∑ j ∈ Finset.range (N + 1), piece j η| ≤ 1 := by
  rw [sum_piece, chi, abs_of_nonneg scalarCut.nonneg]
  exact scalarCut.le_one

theorem eventually_sum_piece_one (η : Space n) :
    ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.range (N + 1), piece j η = 1 := by
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt ‖xi η‖ one_lt_two
  filter_upwards [eventually_ge_atTop M] with N hN
  exact sum_piece_eq_one (hM.le.trans (pow_le_pow_right₀ one_le_two hN))

theorem schwartz_inversion_at (u : 𝓢(Space n, ℂ)) (x : Space n) :
    u x = ∫ η, Real.fourierChar ⟪η, x⟫ • 𝓕 u η := by
  conv_lhs => rw [← fourierInv_fourier_eq (F := 𝓢(Space n, ℂ)) u]
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]

theorem tendsto_smoothBlock_deriv (m : Fin k → Space n) (u : 𝓢(Space n, ℂ)) (x : Space n) :
    Tendsto (fun N ↦ ∑ j ∈ Finset.range N, (∂^{m} (smoothBlock j u)) x)
      atTop (𝓝 ((∂^{m} u) x)) := by
  let g : ℕ → 𝓢(Space n, ℂ) := fun N ↦ ∑ j ∈ Finset.range (N + 1), ∂^{m} (smoothBlock j u)
  let v := ∂^{m} u
  rw [← tendsto_add_atTop_iff_nat 1]
  simp_rw [← sum_apply]
  change Tendsto (fun N ↦ g N x) atTop (𝓝 (v x))
  simp_rw [schwartz_inversion_at (g _) x, schwartz_inversion_at v x]
  refine tendsto_integral_of_dominated_convergence
    (F := fun N η ↦ Real.fourierChar ⟪η, x⟫ • 𝓕 (g N) η)
    (f := fun η ↦ Real.fourierChar ⟪η, x⟫ • 𝓕 v η)
    (fun η ↦ ‖𝓕 v η‖) (fun N ↦ ?_) (𝓕 v).integrable.norm (fun N ↦ ?_) ?_
  · exact (show Continuous (fun η ↦ Real.fourierChar ⟪η, x⟫ • 𝓕 (g N) η) by
      fun_prop).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun η ↦ ?_
    rw [Circle.norm_smul, show 𝓕 (g N) η = _ from fourier_sum_smoothBlock_deriv m N u η,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (sum_piece_abs_le _ _)
  · refine Filter.Eventually.of_forall fun η ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_sum_piece_one η] with N hN
    rw [show 𝓕 (g N) η = _ from fourier_sum_smoothBlock_deriv m N u η, hN, Complex.ofReal_one,
      one_mul]

end Strauss.Ten
