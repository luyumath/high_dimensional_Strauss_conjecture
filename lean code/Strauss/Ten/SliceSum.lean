module

public import Strauss.Ten.SliceBlock
public import Strauss.Ten.LpRebuild

/-! Triangle inequality and the passage from finite frequency sums to Schwartz data. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

variable (i : Fin (n+1)) {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
  (r : ℝ≥0∞) [Fact (1 ≤ r)]

def sliceTestLinear (w : SliceBase n) : 𝓢(Space (n+1), ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) where
  toFun g := sliceTest i hη hc g w
  map_add' g f := by
    ext y
    simp only [sliceTest_apply, sliceWindow, add_apply, mul_add]
  map_smul' c g := by
    ext y
    simp only [sliceTest_apply, sliceWindow, smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_left_comm]

def sliceProjection (j : ℕ) (w : SliceBase n) :
    𝓢(Space (n+1), ℂ) →ₗ[ℂ] SpatialLp 1 r :=
  (SchwartzMap.toLpCLM ℂ ℂ r volume).toLinearMap.comp
    ((smoothBlock j).toLinearMap.comp (lineLift.toLinearMap.comp (sliceTestLinear i hη hc w)))

theorem sliceBlockNorm_eq (j : ℕ) (v : 𝓢(Space (n+1), ℂ)) (w : SliceBase n) :
    sliceBlockNorm i hη hc r j v w = ‖sliceProjection i hη hc r j w v‖ₑ := rfl

def sliceBlockTotal (j : ℕ) (v : 𝓢(Space (n+1), ℂ)) :=
  eLpNorm (sliceBlockNorm i hη hc r j v) r (sliceMeasure n)

theorem sliceBlockTotal_add (j : ℕ) (v u : 𝓢(Space (n+1), ℂ)) :
    sliceBlockTotal i hη hc r j (v+u) ≤
      sliceBlockTotal i hη hc r j v + sliceBlockTotal i hη hc r j u := by
  unfold sliceBlockTotal
  refine le_trans ?_ (eLpNorm_add_le (Fact.out : 1 ≤ r))
  refine eLpNorm_mono_eNorm (measurable_sliceBlockNorm i hη hc r j (v+u)).aestronglyMeasurable
    fun w ↦ ?_
  simp only [eNorm_eq_self, Pi.add_apply, sliceBlockNorm_eq, map_add]
  exact eNorm_add_le _ _

theorem sliceBlockTotal_sum (j : ℕ) (S : Finset ℕ) (v : ℕ → 𝓢(Space (n+1), ℂ)) :
    sliceBlockTotal i hη hc r j (∑ ℓ ∈ S, v ℓ) ≤
      ∑ ℓ ∈ S, sliceBlockTotal i hη hc r j (v ℓ) := by
  unfold sliceBlockTotal
  refine le_trans ?_ (eLpNorm_sum_le (f := fun ℓ ↦ sliceBlockNorm i hη hc r j (v ℓ))
    (Fact.out : 1 ≤ r))
  refine eLpNorm_mono_eNorm (measurable_sliceBlockNorm i hη hc r j _).aestronglyMeasurable
    fun w ↦ ?_
  simp only [eNorm_eq_self, Finset.sum_apply, sliceBlockNorm_eq, map_sum]
  exact eNorm_sum_le _ _

variable {r}

theorem tendsto_smooth_remainder (ht : r ≠ ⊤) (v : 𝓢(Space (n+1), ℂ)) :
    Tendsto (fun N ↦ ‖(v - ∑ ℓ ∈ Finset.range N, smoothBlock ℓ v).toLp r‖ₑ) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := v.toLp r)).sub (tendsto_sum_smooth_lp ht v)
  rw [sub_self] at h
  have h' := h.eNorm
  rw [eNorm_zero] at h'
  simpa only [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_sub, map_sum] using h'

theorem sliceBlockTotal_tsum (ht : r ≠ ⊤) (j : ℕ) (v : 𝓢(Space (n+1), ℂ)) :
    sliceBlockTotal i hη hc r j v ≤
      ∑' ℓ, sliceBlockTotal i hη hc r j (smoothBlock ℓ v) := by
  obtain ⟨C,hC,h⟩ := sliceBlockNorm_low i hη hc ht
  let s (N : ℕ) := ∑ ℓ ∈ Finset.range N, smoothBlock ℓ v
  let B := ∑' ℓ, sliceBlockTotal i hη hc r j (smoothBlock ℓ v)
  have htend : Tendsto (fun N ↦ B + C * ‖(v - s N).toLp r‖ₑ) atTop (𝓝 B) := by
    have H := (tendsto_const_nhds (x := B)).add
      (ENNReal.Tendsto.const_mul (tendsto_smooth_remainder ht v) (Or.inr hC))
    simpa only [mul_zero, add_zero] using H
  refine ge_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)
  have hu := sliceBlockTotal_add i hη hc r j (s N) (v - s N)
  rw [add_sub_cancel] at hu
  exact hu.trans (add_le_add
    ((sliceBlockTotal_sum i hη hc r j (Finset.range N) (fun ℓ ↦ smoothBlock ℓ v)).trans
      (sum_le_tsum _)) (h j _))

end Strauss.Ten
