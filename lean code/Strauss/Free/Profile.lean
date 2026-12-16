module

public import Strauss.Free.Schwartz
public import Strauss.Free.Vendor.PDE.Analysis.Fourier.L1Reconstruction.Parametric

/-! Differentiation of the inverse Fourier integral in Lemma 2.A1 (1). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open PDE.Analysis.Fourier

namespace Strauss.Free
variable {n : ℕ}

/-- Mathlib's Laplacian symbol, in the angular frequency used in (2.4). -/
theorem fourier_laplacian (h : 𝓢(Space n, ℂ)) (η : Space n) :
    𝓕 (Δ h) η = -(‖xi η‖ ^ 2) • 𝓕 h η := by
  rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM,
    SchwartzMap.fourierMultiplierCLM_apply, fourier_smul, fourier_fourierInv_eq,
    smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply (Function.hasTemperateGrowth_norm_sq _),
    smul_smul, norm_xi, mul_pow (2 * Real.pi), neg_mul]

/-- Time differentiation replaces the Cauchy data by the velocity and Laplacian. -/
theorem hasDerivAt_profile (h k : 𝓢(Space n, ℂ)) (η : Space n) (t : ℝ) :
    HasDerivAt (fun u ↦ profile u h k η) (profile t k (Δ h) η) t := by
  simp_rw [profile_apply, fourier_laplacian]
  apply (((hasDerivAt_cosine t η).smul_const (𝓕 h η)).add
    ((hasDerivAt_sine t η).smul_const (𝓕 k η))).congr_deriv
  rw [smul_smul, mul_comm (sine t η), add_comm]

/-- Both moments needed to differentiate on compact time intervals. -/
theorem profile_bound (h k : 𝓢(Space n, ℂ)) (T : ℝ) :
    ∃ b : Space n → ℝ, Integrable b ∧ Integrable (fun η ↦ ‖η‖ * b η) ∧
      ∀ t : ℝ, |t| ≤ T → ∀ η, ‖profile t h k η‖ ≤ b η := by
  refine ⟨fun η ↦ ‖𝓕 h η‖ + T * ‖𝓕 k η‖, (𝓕 h).integrable.norm.add
    ((𝓕 k).integrable.norm.const_mul T), ?_, ?_⟩
  · refine (((𝓕 h).integrable_pow_mul volume 1).add
      (((𝓕 k).integrable_pow_mul volume 1).const_mul T)).congr (Filter.Eventually.of_forall ?_)
    intro η
    simp only [Pi.add_apply, pow_one, mul_add, mul_left_comm _ T]
  · intro t ht η
    rw [profile_apply]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((abs_sine_le t η).trans ht) (norm_nonneg _)

theorem smoothWave_hasFDerivAt (h k : 𝓢(Space n, ℂ)) :
    ContDiff ℝ 1 (fun p : ℝ × Space n ↦ smoothWave p.1 h k p.2) ∧
      ∀ p : ℝ × Space n,
        Integrable (fun η ↦ inverseKernelDerivative η p
          (profile p.1 h k η) (profile p.1 k (Δ h) η)) ∧
        HasFDerivAt (fun q : ℝ × Space n ↦ smoothWave q.1 h k q.2)
          (∫ η, inverseKernelDerivative η p
            (profile p.1 h k η) (profile p.1 k (Δ h) η)) p := by
  simp only [smoothWave, SchwartzMap.fourierInv_coe]
  refine contDiff_one_fourierInv_family (fun t ↦ ⇑(profile t h k))
    (fun t ↦ ⇑(profile t k (Δ h))) (fun t ↦ (profile t h k).continuous.aestronglyMeasurable)
    (fun t ↦ (profile t k (Δ h)).continuous.aestronglyMeasurable) (hasDerivAt_profile h k)
    (fun η ↦ continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_profile k (Δ h) η t).continuousAt) ?_
  intro T _
  obtain ⟨b, hb, hm, hle⟩ := profile_bound h k T
  obtain ⟨c, hc, _, hle'⟩ := profile_bound k (Δ h) T
  exact ⟨b, c, hb, hm, hc, fun t ht η ↦ ⟨hle t ht η, hle' t ht η⟩⟩

end Strauss.Free
