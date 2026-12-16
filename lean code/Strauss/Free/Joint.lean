module

public import Strauss.Free.Profile
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Arbitrary joint derivatives of the Schwartz solution in Lemma 2.A1 (1). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open PDE.Analysis.Fourier LineDeriv

namespace Strauss.Free
variable {n : ℕ}

theorem fourier_line (h : 𝓢(Space n, ℂ)) (v η : Space n) :
    𝓕 (∂_{v} h) η = (2 * Real.pi * Complex.I) • (⟪η, v⟫ • 𝓕 h η) := by
  have hv : Function.HasTemperateGrowth (fun z ↦ ⟪z, v⟫) :=
    ((innerSL ℝ).flip v).hasTemperateGrowth
  rw [SchwartzMap.fourier_lineDerivOp_eq, smul_apply, SchwartzMap.smulLeftCLM_apply_apply hv]

theorem profile_direction (h k : 𝓢(Space n, ℂ)) (q : ℝ × Space n) (t : ℝ) (η : Space n) :
    profile t (q.1 • k + ∂_{q.2} h) (q.1 • Δ h + ∂_{q.2} k) η =
      q.1 • profile t k (Δ h) η +
        (2 * Real.pi * Complex.I) • (⟪η, q.2⟫ • profile t h k η) := by
  rw [profile_apply, profile_apply, profile_apply, FourierTransform.fourier_add, FourierTransform.fourier_add, FourierTransform.fourier_smul,
    FourierTransform.fourier_smul, add_apply, add_apply, smul_apply, smul_apply, fourier_line, fourier_line]
  simp only [Complex.real_smul, smul_eq_mul]
  ring

/-- Each joint derivative is again a wave with Schwartz Cauchy data. -/
theorem fderiv_smoothWave (h k : 𝓢(Space n, ℂ)) (p q : ℝ × Space n) :
    fderiv ℝ (fun z : ℝ × Space n ↦ smoothWave z.1 h k z.2) p q =
      smoothWave p.1 (q.1 • k + ∂_{q.2} h) (q.1 • Δ h + ∂_{q.2} k) p.2 := by
  obtain ⟨hi, hd⟩ := (smoothWave_hasFDerivAt h k).2 p
  rw [hd.fderiv, ContinuousLinearMap.integral_apply hi, smoothWave,
    SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  simp only [inverseKernelDerivative_apply, Circle.smul_def, profile_direction]

theorem contDiff_smoothWave (h k : 𝓢(Space n, ℂ)) :
    ContDiff ℝ ∞ (fun p : ℝ × Space n ↦ smoothWave p.1 h k p.2) := by
  rw [contDiff_infty]
  intro r
  induction r generalizing h k with
  | zero =>
    exact (smoothWave_hasFDerivAt h k).1.of_le (by simp)
  | succ r ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨(smoothWave_hasFDerivAt h k).1.differentiable (by simp), by simp, fun q ↦ ?_⟩
    simp_rw [fderiv_smoothWave]
    exact ih _ _

theorem hasDerivAt_smoothWave (h k : 𝓢(Space n, ℂ)) (x : Space n) (t : ℝ) :
    HasDerivAt (fun u ↦ smoothWave u h k x) (smoothWave t k (Δ h) x) t := by
  obtain ⟨hi, hd⟩ := (smoothWave_hasFDerivAt h k).2 (t, x)
  have hp : HasDerivAt (fun r : ℝ ↦ (r, x)) ((1 : ℝ), (0 : Space n)) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  apply (hd.comp_hasDerivAt t hp).congr_deriv
  rw [ContinuousLinearMap.integral_apply hi, smoothWave, SchwartzMap.fourierInv_coe,
    Real.fourierInv_eq]
  simp [inverseKernelDerivative_apply, Circle.smul_def]

theorem laplacian_smoothWave (h k : 𝓢(Space n, ℂ)) (t : ℝ) :
    Δ (smoothWave t h k) = smoothWave t (Δ h) (Δ k) := by
  suffices he : 𝓕 (Δ (smoothWave t h k)) = 𝓕 (smoothWave t (Δ h) (Δ k)) by
    simpa using congrArg (fun z : 𝓢(Space n, ℂ) ↦ 𝓕⁻ z) he
  ext η
  rw [fourier_laplacian, fourier_smoothWave, fourier_smoothWave, fourier_laplacian,
    fourier_laplacian, smul_add, smul_comm _ (cosine t η), smul_comm _ (sine t η)]

end Strauss.Free
