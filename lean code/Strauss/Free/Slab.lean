module

public import Strauss.Free.FluxInfinity
public import Strauss.Free.Vendor.PDE.Analysis.MeasureTheory.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integrability on bounded time intervals for Lemma 2.A1 (2). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set

namespace Strauss.Free
variable {n : ℕ}

theorem wave_zero_data (t : ℝ) : wave t (0 : L2 n) 0 = 0 := by
  apply (Lp.fourierTransformₗᵢ (Space n) ℂ).injective
  change 𝓕 (wave t (0 : L2 n) 0) = 𝓕 (0 : L2 n)
  apply Lp.ext
  have he := fourier_wave t (0 : L2 n) 0
  rw [FourierTransform.fourier_zero] at he ⊢
  filter_upwards [he, Lp.coeFn_zero ℂ 2 (volume : Measure (Space n))] with η ha hb
  rw [ha, hb, Pi.zero_apply, smul_zero, smul_zero, add_zero]

theorem norm_wave_le {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) (h k : L2 n) :
    ‖wave t h k‖ ≤ ‖h‖ + T * ‖k‖ := by
  simpa only [wave_zero_data, sub_zero] using norm_wave_sub_le ht hT h k 0 0

theorem integral_realWave_sq (h k : 𝓢(Space n, ℝ)) (t : ℝ) :
    (∫ x, realWave t h k x ^ 2) =
      ‖wave t ((complexify h).toLp 2) ((complexify k).toLp 2)‖ ^ 2 := by
  rw [← realWave_toLp, Lp.norm_sq_eq_integral_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [(complexify (realWave t h k)).coeFn_toLp 2] with x hx
  rw [hx, complexify_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The norm estimate from the multipliers makes the space-time use of Fubini legitimate. -/
theorem memLp_realWave_slab (h k : 𝓢(Space n, ℝ)) {T : ℝ} (hT : 0 ≤ T) :
    MemLp (fun p : ℝ × Space n ↦ realWave p.1 h k p.2) 2
      ((volume.restrict (uIoc 0 T)).prod volume) := by
  have hc := (contDiff_realWave h k).continuous
  rw [uIoc_of_le hT, memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
  refine (integrable_prod_iff (hc.pow 2).aestronglyMeasurable).mpr
    ⟨Filter.Eventually.of_forall fun s ↦ integrable_square (realWave s h k), ?_⟩
  let B := ‖(complexify h).toLp 2‖ + T * ‖(complexify k).toLp 2‖
  have hi : IntegrableOn (fun _ : ℝ ↦ B ^ 2) (Ioc 0 T) volume :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine hi.mono' ((hc.pow 2).norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  change ‖∫ x, ‖realWave s h k x ^ 2‖‖ ≤ B ^ 2
  simp only [Real.norm_eq_abs, abs_pow, sq_abs, integral_realWave_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_wave_le hs.1.le hs.2 _ _) 2

theorem integrable_fluxDiv_slab (h k : 𝓢(Space n, ℝ)) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (Function.uncurry fun s ↦ fluxDiv (realWave s h k) (realWave s k (Δ h)))
      ((volume.restrict (uIoc 0 T)).prod volume) := by
  simp only [Function.uncurry_def, fluxDiv_eq, laplacian_realWave, coord_realWave]
  exact ((memLp_realWave_slab k (Δ h) hT).integrable_mul
    (memLp_realWave_slab (Δ h) (Δ k) hT)).add (integrable_finsetSum Finset.univ fun i _ ↦
      (memLp_realWave_slab (coord i h) (coord i k) hT).integrable_mul
        (memLp_realWave_slab (coord i k) (coord i (Δ h)) hT))

theorem continuous_fluxDiv_time (h k : 𝓢(Space n, ℝ)) (x : Space n) :
    Continuous (fun t ↦ fluxDiv (realWave t h k) (realWave t k (Δ h)) x) := by
  simp_rw [← fderiv_energy_time]
  exact ((contDiff_energy h k).continuous_fderiv (by simp)).comp
    (continuous_id.prodMk continuous_const) |>.clm_apply continuous_const

theorem total_energy (h k : 𝓢(Space n, ℝ)) {T : ℝ} (hT : 0 ≤ T) :
    (∫ x, energy h k T x) = ∫ x, energy h k 0 x := by
  apply sub_eq_zero.mp
  have hi (t : ℝ) : Integrable (energy h k t) := integrable_density _ _
  rw [← integral_sub (hi T) (hi 0)]
  have he (x : Space n) : energy h k T x - energy h k 0 x =
      ∫ t in (0 : ℝ)..T, fluxDiv (realWave t h k) (realWave t k (Δ h)) x :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_energy h k t x)
      ((continuous_fluxDiv_time h k x).intervalIntegrable 0 T)).symm
  simp_rw [he]
  rw [← intervalIntegral_integral_swap (integrable_fluxDiv_slab h k hT)]
  simp [integral_fluxDiv]

end Strauss.Free
