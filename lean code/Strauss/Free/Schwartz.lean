module

public import Strauss.Free.Growth
public import Mathlib.Analysis.Distribution.FourierMultiplier

/-! The Schwartz representative of the free evolution, Lemma 2.A1 and (2.4). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform
open scoped SchwartzMap ComplexConjugate RealInnerProductSpace

namespace Strauss.Free
variable {n : ℕ}

/-- The two terms of (2.4), before inversion. -/
def profile (t : ℝ) (h k : 𝓢(Space n, ℂ)) : 𝓢(Space n, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (cosine t) (𝓕 h) +
    SchwartzMap.smulLeftCLM ℂ (sine t) (𝓕 k)

theorem profile_apply (t : ℝ) (h k : 𝓢(Space n, ℂ)) (η : Space n) :
    profile t h k η = cosine t η • (𝓕 h) η + sine t η • (𝓕 k) η := by
  have hc : Function.HasTemperateGrowth (cosine (n := n) t) :=
    growth_at_time growth_multipliers.1 t
  have hs : Function.HasTemperateGrowth (sine (n := n) t) :=
    growth_at_time growth_multipliers.2 t
  rw [profile, add_apply, SchwartzMap.smulLeftCLM_apply_apply hc,
    SchwartzMap.smulLeftCLM_apply_apply hs]

/-- The inverse transform is Schwartz at every fixed time. -/
def smoothWave (t : ℝ) (h k : 𝓢(Space n, ℂ)) : 𝓢(Space n, ℂ) := 𝓕⁻ (profile t h k)

theorem fourier_smoothWave (t : ℝ) (h k : 𝓢(Space n, ℂ)) (η : Space n) :
    𝓕 (smoothWave t h k) η =
      cosine t η • 𝓕 h η + sine t η • 𝓕 k η := by
  rw [smoothWave, fourier_fourierInv_eq, profile_apply]

theorem smoothWave_toLp (t : ℝ) (h k : 𝓢(Space n, ℂ)) :
    (smoothWave t h k).toLp 2 = wave t (h.toLp 2) (k.toLp 2) := by
  apply (Lp.fourierTransformₗᵢ (Space n) ℂ).injective
  change 𝓕 ((smoothWave t h k).toLp 2) = 𝓕 (wave t (h.toLp 2) (k.toLp 2))
  rw [SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕 (smoothWave t h k)).coeFn_toLp 2, fourier_wave_schwartz t h k]
    with η ha hb
  rw [ha, fourier_smoothWave, hb]

@[simp] theorem smoothWave_zero (h k : 𝓢(Space n, ℂ)) : smoothWave 0 h k = h := by
  have hp : profile 0 h k = 𝓕 h := by
    ext η
    simp [profile_apply, sine, cosine]
  rw [smoothWave, hp, fourierInv_fourier_eq]

/-- Conjugation and frequency reflection in the Fourier convention of (2.4). -/
theorem fourier_conjugate (h : 𝓢(Space n, ℂ)) (η : Space n) :
    𝓕 (h.postcompCLM Complex.conjCLE.toContinuousLinearMap) η = conj (𝓕 h (-η)) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq',
    Real.fourier_eq', ← integral_conj]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  change _ • conj (h x) = _
  simp [smul_eq_mul, ← Complex.exp_conj, inner_neg_right, map_ofNat]

/-- Complexification of real data for use with Fourier inversion. -/
def complexify (h : 𝓢(Space n, ℝ)) : 𝓢(Space n, ℂ) := h.postcompCLM Complex.ofRealCLM

@[simp] theorem complexify_apply (h : 𝓢(Space n, ℝ)) (x : Space n) :
    complexify h x = (h x : ℂ) := rfl

theorem conjugate_fourier_complexify (h : 𝓢(Space n, ℝ)) (η : Space n) :
    conj (𝓕 (complexify h) (-η)) = 𝓕 (complexify h) η := by
  rw [← fourier_conjugate]
  have he : (complexify h).postcompCLM Complex.conjCLE.toContinuousLinearMap = complexify h := by
    ext x
    exact Complex.conj_ofReal _
  rw [he]

theorem smoothWave_real (t : ℝ) (h k : 𝓢(Space n, ℝ)) (x : Space n) :
    conj (smoothWave t (complexify h) (complexify k) x) =
      smoothWave t (complexify h) (complexify k) x := by
  let v := smoothWave t (complexify h) (complexify k)
  have he : 𝓕 (v.postcompCLM Complex.conjCLE.toContinuousLinearMap) = 𝓕 v := by
    ext η
    rw [fourier_conjugate]
    have hn : ‖xi (-η)‖ = ‖xi η‖ := by simp [xi]
    simp only [v, fourier_smoothWave, cosine, sine, hn, Complex.real_smul, map_add,
      map_mul, Complex.conj_ofReal, conjugate_fourier_complexify]
  apply_fun (fun u : 𝓢(Space n, ℂ) ↦ 𝓕⁻ u) at he
  simp only [fourierInv_fourier_eq] at he
  exact congrArg (fun u : 𝓢(Space n, ℂ) ↦ u x) he

/-- Real-valued representative, with the same initial data as in Lemma 2.A1. -/
def realWave (t : ℝ) (h k : 𝓢(Space n, ℝ)) : 𝓢(Space n, ℝ) :=
  (smoothWave t (complexify h) (complexify k)).postcompCLM Complex.reCLM

theorem complexify_realWave (t : ℝ) (h k : 𝓢(Space n, ℝ)) :
    complexify (realWave t h k) = smoothWave t (complexify h) (complexify k) := by
  ext x
  exact Complex.conj_eq_iff_re.mp (smoothWave_real t h k x)

theorem fourier_realWave (t : ℝ) (h k : 𝓢(Space n, ℝ)) (η : Space n) :
    𝓕 (complexify (realWave t h k)) η =
      cosine t η • 𝓕 (complexify h) η + sine t η • 𝓕 (complexify k) η := by
  rw [complexify_realWave, fourier_smoothWave]

theorem realWave_toLp (t : ℝ) (h k : 𝓢(Space n, ℝ)) :
    (complexify (realWave t h k)).toLp 2 =
      wave t ((complexify h).toLp 2) ((complexify k).toLp 2) := by
  rw [complexify_realWave, smoothWave_toLp]

@[simp] theorem realWave_zero (h k : 𝓢(Space n, ℝ)) : realWave 0 h k = h := by
  unfold realWave
  rw [smoothWave_zero]
  rfl

end Strauss.Free
