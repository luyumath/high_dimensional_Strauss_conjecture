module

public import Strauss.High.PolarIntegrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Joint continuity and absolute integrability of each phase. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open scoped SchwartzMap RealInnerProductSpace
variable {n k D : ℕ} {N t r R : ℝ} {x : Space n} {F G : 𝓢(Space n, ℂ)}
variable {s : ℂ} {j : ℤ}
variable {z : sphere (0 : Space n) 1 → ℝ}
variable {a : sphere (0 : Space n) 1 → ℝ → ℂ}


theorem cutSpectrum_continuous (F : 𝓢(Space n, ℂ)) (d : ℕ) (N : ℝ) :
    Continuous (Function.uncurry (cutSpectrum F d N)) := by
  have hy : Continuous (fun p : sphere (0 : Space n) 1 × ℝ => (p.1 : Space n)) :=
    continuous_subtype_val.comp continuous_fst
  have hv : Continuous (fun p : sphere (0 : Space n) 1 × ℝ => N • (p.1 : Space n)) :=
    (continuous_const (y := N)).smul hy
  exact ((cutPower_smooth d).continuous.comp continuous_snd).mul
    (F.continuous.comp (continuous_snd.smul hv))

theorem waveAmplitude_continuous (F G : 𝓢(Space n, ℂ)) (s : ℂ) (N : ℝ) :
    Continuous (Function.uncurry (waveAmplitude F G s N)) :=
  (continuous_const.mul (cutSpectrum_continuous F (n-1) N)).add
    (continuous_const.mul (cutSpectrum_continuous G (n-2) N))

theorem oscillatoryRay_integrable (N : ℝ) (hz : Continuous z)
    (hc : Continuous (Function.uncurry a)) {A : ℝ} (ha : RayBounds k A a) :
    Integrable (Function.uncurry (oscillatoryRay N z a))
      ((volume : Measure (Space n)).toSphere.prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hp : Continuous (fun p : sphere (0 : Space n) 1 × ℝ => N*z p.1*p.2) :=
    (continuous_const.mul (hz.comp continuous_fst)).mul continuous_snd
  have hf : Continuous (Function.uncurry (oscillatoryRay N z a)) :=
    ((Complex.continuous_ofReal.comp hp).mul continuous_const).cexp.mul hc
  apply hf.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ.prod (isCompact_Icc (a := (1/2:ℝ)) (b := 2)))
  rintro ⟨y,r⟩ hy
  refine ⟨mem_univ y, ?_⟩
  by_contra hr
  have he := PaleyWiener.tsupport_subset_Icc_iff_isSupportedOnIcc.mp (ha y).2.1 r hr
  apply hy
  simp [oscillatoryRay, he]

end Strauss.High.Grid
end
