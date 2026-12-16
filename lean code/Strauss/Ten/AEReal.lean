module

public import Strauss.Ten.LowSmooth

/-! Real-valued representatives for convolution on spatial Lᵣ spaces. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open ComplexConjugate Filter
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {r q : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)]

def AEReal (v : Space n → ℂ) : Prop := ∀ᵐ x ∂volume, (v x).im = 0

theorem AEReal.congr {u v : Space n → ℂ} (h : AEReal u) (he : u =ᵐ[volume] v) :
    AEReal v := by
  filter_upwards [h, he] with x hx he'
  rw [← he', hx]

theorem AEReal.pointwise {u : Space n → ℂ} (h : AEReal u) (hu : Continuous u) :
    RealValued u := by
  have he : Complex.im ∘ u =ᵐ[volume] fun _ ↦ (0:ℝ) := h
  exact fun x ↦ congrFun (Measure.eq_of_ae_eq he (Complex.continuous_im.comp hu)
    continuous_const) x

theorem real_convolution {K v : Space n → ℂ} (hK : RealValued K) (hv : AEReal v) :
    RealValued (MeasureTheory.convolution K v (ContinuousLinearMap.lsmul ℂ ℂ) volume) := by
  intro x
  rw [← Complex.conj_eq_iff_im, convolution_def, ← integral_conj]
  refine integral_congr_ae ?_
  have h : ∀ᵐ t ∂volume, (v (x-t)).im = 0 :=
    (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hv
  filter_upwards [h] with t ht
  change conj (K t * v (x-t)) = K t * v (x-t)
  rw [map_mul, Complex.conj_eq_iff_im.mpr (hK t), Complex.conj_eq_iff_im.mpr ht]

theorem lowSum_ae_convolution (ht : r ≠ ⊤) (N : ℕ) (v : SpatialLp n r) :
    lowSum ht N v =ᵐ[volume] MeasureTheory.convolution (⇑(radialApprox N)) (⇑v)
      (ContinuousLinearMap.lsmul ℂ ℂ) volume := by
  obtain ⟨ha,he,_⟩ := youngIndex_spec (le_refl r)
  obtain ⟨w,hw,hw',_⟩ := kernel_young ha he (radialApprox N) v
  rw [← sum_distribBlock_radial, ← lowSum_distrib ht] at hw
  exact (ae_eq_of_distrib_eq hw).trans hw'

end Strauss.Ten
