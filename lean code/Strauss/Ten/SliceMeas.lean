module

public import Strauss.Ten.ReverseBlock

/-! Measurable families of projected Schwartz functions and their line norms. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

variable {X : Type*} [MeasurableSpace X]

theorem measurable_param_transform {f : X → Space n → ℂ}
    (hf : Measurable (Function.uncurry f)) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Measurable fun p : X × Space n ↦
      ∫ x : Space n, Real.fourierChar (φ ⟪x, p.2⟫) • f p.1 x := by
  have hi : Measurable (fun p : (X × Space n) × Space n ↦ ⟪p.2, p.1.2⟫) :=
    (continuous_inner (𝕜 := ℝ) (E := Space n)).measurable.comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have h := ((Real.continuous_fourierChar.comp hφ).stronglyMeasurable.comp_measurable hi).smul
    (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  exact (h.integral_prod_right' (ν := (volume : Measure (Space n)))).measurable

theorem measurable_param_fourier {u : X → 𝓢(Space n, ℂ)}
    (hu : Measurable (fun p : X × Space n ↦ u p.1 p.2)) :
    Measurable (fun p : X × Space n ↦ 𝓕 (u p.1) p.2) := by
  simp only [SchwartzMap.fourier_coe, Real.fourier_eq]
  exact measurable_param_transform (f := fun t ↦ ⇑(u t)) hu continuous_neg

theorem measurable_param_block {u : X → 𝓢(Space n, ℂ)}
    (hu : Measurable (fun p : X × Space n ↦ u p.1 p.2)) (j : ℕ) :
    Measurable (fun p : X × Space n ↦ smoothBlock j (u p.1) p.2) := by
  have he : (fun p : X × Space n ↦ smoothBlock j (u p.1) p.2) =
      fun p : X × Space n ↦ ∫ η : Space n, Real.fourierChar ⟪η, p.2⟫ •
        (pieceSymbol j η * 𝓕 (u p.1) η) := by
    funext p
    rw [schwartz_inversion_at (smoothBlock j (u p.1))]
    simp only [fourier_smoothBlock, pieceSymbol_apply]
  rw [he]
  exact measurable_param_transform
    (f := fun t η ↦ pieceSymbol j η * 𝓕 (u t) η)
    (((pieceSymbol j).continuous.measurable.comp measurable_snd).mul
      (measurable_param_fourier (u := u) hu)) continuous_id

variable {η : ℝ → ℂ} (i : Fin (n + 1)) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
  (r : ℝ≥0∞) [Fact (1 ≤ r)]

def sliceBlockNorm (j : ℕ) (v : 𝓢(Space (n + 1), ℂ)) (w : SliceBase n) : ℝ≥0∞ :=
  lineBlockNorm r j (sliceTest i hη hc v w)

theorem measurable_sliceBlockNorm (j : ℕ) (v : 𝓢(Space (n + 1), ℂ)) :
    Measurable (sliceBlockNorm i hη hc r j v) := by
  let g (w : SliceBase n) := lineLift (sliceTest i hη hc v w)
  have hg : Measurable (fun p : SliceBase n × Space 1 ↦ g p.1 p.2) :=
    (measurable_sliceWindow i hη.continuous.measurable v.continuous.measurable).comp
      (measurable_fst.prodMk (lineCoord.continuous.measurable.comp measurable_snd))
  have hm := measurable_eLpNorm_section (ν := volume) (f := fun w ↦ ⇑(smoothBlock j (g w)))
    (measurable_param_block (u := g) hg j) r
  simp only [eLpNorm_schwartz] at hm
  exact hm

def sliceBesov (σ : ℝ) (v : 𝓢(Space (n + 1), ℂ)) (w : SliceBase n) : ℝ≥0∞ :=
  eFreqNorm σ (fun j ↦ sliceBlockNorm i hη hc r j v w)

theorem measurable_sliceBesov (σ : ℝ) (v : 𝓢(Space (n + 1), ℂ)) :
    Measurable (sliceBesov i hη hc r σ v) :=
  measurable_eFreqNorm σ (b := fun j ↦ sliceBlockNorm i hη hc r j v)
    (fun j ↦ measurable_sliceBlockNorm i hη hc r j v)

end Strauss.Ten
