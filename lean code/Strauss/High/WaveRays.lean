module

public import Strauss.High.RayIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact two-phase formula for each dyadic piece of the free wave. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open scoped SchwartzMap RealInnerProductSpace
variable {n k D : ℕ} {N t r R : ℝ} {x : Space n} {F G : 𝓢(Space n, ℂ)}
variable {s : ℂ} {j : ℤ}


theorem wave_piece_rays (hn : 2 ≤ n) (F G : 𝓢(Space n, ℂ)) (t : ℝ) (x : Space n) (j : ℤ) :
    let N := (2:ℝ)^j
    inverseRadian (annulusPart (waveSpectrum F G t) j) x =
      (∫ y : sphere (0 : Space n) 1, radialIntegral (N*(⟪x,(y : Space n)⟫+t))
        (waveAmplitude F G (-Complex.I) N y) ∂(volume : Measure (Space n)).toSphere) +
      (∫ y : sphere (0 : Space n) 1, radialIntegral (N*(⟪x,(y : Space n)⟫-t))
        (waveAmplitude F G Complex.I N y) ∂(volume : Measure (Space n)).toSphere) := by
  intro N
  have hN : 0 < N := by unfold N; positivity
  have hc : Continuous (fun y : sphere (0 : Space n) 1 => ⟪x,(y : Space n)⟫) :=
    continuous_const.inner continuous_subtype_val
  obtain ⟨_, _, ha⟩ := waveAmplitude_bound hn F G 0 0
  have hp := oscillatoryRay_integrable N (hc.add (continuous_const (y := t)))
    (waveAmplitude_continuous F G (-Complex.I) N) (ha N hN.le _ (by simp))
  have hm := oscillatoryRay_integrable N (hc.sub (continuous_const (y := t)))
    (waveAmplitude_continuous F G Complex.I N) (ha N hN.le _ Complex.norm_I)
  have hi := annulusPart_integrable (waveSpectrum_integrable F G t) j
  rw [inverseRadian_polar (by omega) hN hi]
  refine Eq.trans ?_ (integral_add hp.integral_prod_left hm.integral_prod_left)
  apply integral_congr_ae
  filter_upwards [hp.prod_right_ae, hm.prod_right_ae] with y h₁ h₂
  refine Eq.trans ?_ (integral_add h₁ h₂)
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  exact polar_integrand hn F G j t x y hr

theorem data_ray_representation (hn : 2 ≤ n) (f g : SpatialTest n) (k D : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (x : Space n) (j : ℤ),
      let N := (2:ℝ)^j
      RayRepresentation k (C*N^(2*m n)*(1+N)^(-(D:ℝ))) N t x
        (inverseRadian (annulusPart (waveSpectrum (dataSpectrum f) (dataSpectrum g) t) j) x) := by
  obtain ⟨C,hC,h⟩ := data_amplitudes hn f g k D
  refine ⟨C,hC,?_⟩
  intro t x j N
  obtain ⟨hp,hm⟩ := h N (by unfold N; positivity)
  exact ⟨_, _, hp, hm, wave_piece_rays hn _ _ t x j⟩

end Strauss.High.Grid
end
