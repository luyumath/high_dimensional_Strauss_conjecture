module

public import Strauss.Free.Cauchy
public import Strauss.Free.Vendor.PDE.FDeriv.PartialDeriv

/-! Spatial derivatives of the real Schwartz wave for the energy calculation in Lemma 2.A1. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open LineDeriv

namespace Strauss.Free
variable {n : ℕ}

theorem complexify_line (v : Space n) (h : 𝓢(Space n, ℝ)) :
    complexify (∂_{v} h) = ∂_{v} (complexify h) := by
  ext x
  rw [complexify, SchwartzMap.postcompCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change _ = fderiv ℝ (Complex.ofRealCLM ∘ ⇑h) x v
  rw [Complex.ofRealCLM.fderiv_comp_left h.differentiableAt]
  rfl

theorem complexify_injective :
    Function.Injective (complexify (n := n)) := by
  intro f g he
  ext x
  exact congrArg (fun z : 𝓢(Space n, ℂ) ↦ (z x).re) he

theorem fourier_inj {f g : 𝓢(Space n, ℂ)} (he : ∀ η, 𝓕 f η = 𝓕 g η) : f = g := by
  have he' : 𝓕 f = 𝓕 g := by ext η; exact he η
  simpa using congrArg (fun z : 𝓢(Space n, ℂ) ↦ 𝓕⁻ z) he'

theorem line_realWave (v : Space n) (h k : 𝓢(Space n, ℝ)) (t : ℝ) :
    ∂_{v} (realWave t h k) = realWave t (∂_{v} h) (∂_{v} k) := by
  apply complexify_injective
  apply fourier_inj
  intro η
  rw [complexify_line, fourier_line, fourier_realWave, fourier_realWave,
    complexify_line, complexify_line, fourier_line, fourier_line]
  simp only [Complex.real_smul, smul_eq_mul]
  ring

theorem line_laplacian (v : Space n) (h : 𝓢(Space n, ℝ)) :
    ∂_{v} (Δ h) = Δ (∂_{v} h) := by
  apply complexify_injective
  apply fourier_inj
  intro η
  rw [complexify_line, complexify_laplacian, complexify_laplacian, complexify_line,
    fourier_line, fourier_laplacian, fourier_laplacian, fourier_line]
  simp only [Complex.real_smul, smul_eq_mul]
  ring

/-- A spatial coordinate derivative as another Schwartz function. -/
def coord (i : Fin n) (h : 𝓢(Space n, ℝ)) : 𝓢(Space n, ℝ) :=
  ∂_{EuclideanSpace.single i (1 : ℝ)} h

theorem coord_apply (i : Fin n) (h : 𝓢(Space n, ℝ)) (x : Space n) :
    coord i h x = PDE.partialDeriv i (⇑h) x := by
  rw [coord, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rfl

theorem laplacian_coords (h : 𝓢(Space n, ℝ)) (x : Space n) :
    Δ h x = ∑ i, coord i (coord i h) x := by
  rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [sum_apply, EuclideanSpace.basisFun_apply, coord]

theorem coord_realWave (i : Fin n) (h k : 𝓢(Space n, ℝ)) (t : ℝ) :
    coord i (realWave t h k) = realWave t (coord i h) (coord i k) :=
  line_realWave _ h k t

theorem hasDerivAt_coord (i : Fin n) (h k : 𝓢(Space n, ℝ)) (x : Space n) (t : ℝ) :
    HasDerivAt (fun s ↦ coord i (realWave s h k) x) (coord i (realWave t k (Δ h)) x) t := by
  simp_rw [coord_realWave]
  have hcomm : coord i (Δ h) = Δ (coord i h) := line_laplacian _ h
  rw [hcomm]
  exact hasDerivAt_realWave _ _ _ _

end Strauss.Free
