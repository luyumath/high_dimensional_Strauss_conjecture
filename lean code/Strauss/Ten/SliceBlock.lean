module

public import Strauss.Ten.SliceMeas

/-! The two frequency regimes in the coordinate slice block estimate. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

variable (i : Fin (n + 1)) {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
  {r : ℝ≥0∞} [Fact (1 ≤ r)]

theorem sliceBlockNorm_mono (j : ℕ) (v : 𝓢(Space (n + 1), ℂ))
    (C : ℝ≥0∞) (u : SliceBase n → ℝ → ℂ)
    (h : ∀ w, sliceBlockNorm i hη hc r j v w ≤ C * eLpNorm (u w) r volume) :
    eLpNorm (sliceBlockNorm i hη hc r j v) r (sliceMeasure n) ≤ C * sliceNorm r u := by
  have h0 := zero_lt_one.trans_le (Fact.out : 1 ≤ r)
  unfold sliceNorm
  rw [← eLpNorm_const_mul_ennreal_of_pos h0]
  refine eLpNorm_mono_eNorm (measurable_sliceBlockNorm i hη hc r j v).aestronglyMeasurable
    fun w ↦ ?_
  simpa only [eNorm_eq_self] using h w

theorem sliceBlockNorm_low (ht : r ≠ ⊤) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (j : ℕ) (v : 𝓢(Space (n+1), ℂ)),
      eLpNorm (sliceBlockNorm i hη hc r j v) r (sliceMeasure n) ≤ A * ‖v.toLp r‖ₑ := by
  obtain ⟨C,_,h⟩ := sliceNorm_window_bound i hη.continuous hc
  refine ⟨ENNReal.ofReal (kernelBound 1) * ENNReal.ofReal C,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, fun j v ↦ ?_⟩
  have hv := h (Fact.out : 1 ≤ r) ht v.continuous.measurable
  rw [eLpNorm_schwartz] at hv
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_right hv _)
  exact sliceBlockNorm_mono i hη hc j v _ _ fun w ↦
    lineBlockNorm_le ht j (sliceTest i hη hc v w)

theorem sliceBlockNorm_high (ht : r ≠ ⊤) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ (j ℓ : ℕ), ℓ < j → ∀ v : 𝓢(Space (n+1), ℂ),
      eLpNorm (sliceBlockNorm i hη hc r j (smoothBlock ℓ v)) r (sliceMeasure n) ≤
        B * ENNReal.ofReal (sliceFactor j ℓ) * ‖(smoothBlock ℓ v).toLp r‖ₑ := by
  obtain ⟨C,hC,h⟩ := lineBlockNorm_high
  obtain ⟨D,hD,hd⟩ := sliceNorm_deriv_block i hη hc ht 4
  refine ⟨C * D, ENNReal.mul_ne_top hC hD, fun j ℓ hj v ↦ ?_⟩
  have hv := hd ℓ v
  rw [Nat.cast_ofNat] at hv
  have hm := sliceBlockNorm_mono i hη hc (r := r) j (smoothBlock ℓ v)
    (C * ENNReal.ofReal (dyadic (-4) j))
    (fun w ↦ iteratedDeriv 4 (sliceWindow i η (smoothBlock ℓ v) w))
    (fun w ↦ h ht j (by omega) (sliceTest i hη hc (smoothBlock ℓ v) w))
  refine (hm.trans (mul_le_mul_right hv _)).trans_eq ?_
  rw [sliceFactor, ite_eq_right (not_le_of_gt hj), ENNReal.ofReal_mul (dyadic_pos _ _).le]
  ring

/-- The constant precedes both frequency indices and the Schwartz function. -/
theorem sliceBlock_bound (ht : r ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (j ℓ : ℕ) (v : 𝓢(Space (n+1), ℂ)),
      eLpNorm (sliceBlockNorm i hη hc r j (smoothBlock ℓ v)) r (sliceMeasure n) ≤
        C * ENNReal.ofReal (sliceFactor j ℓ) * ‖(smoothBlock ℓ v).toLp r‖ₑ := by
  obtain ⟨A,hA,ha⟩ := sliceBlockNorm_low i hη hc ht
  obtain ⟨B,hB,hb⟩ := sliceBlockNorm_high i hη hc ht
  refine ⟨max A B,(max_lt (lt_top_iff_ne_top.mpr hA) (lt_top_iff_ne_top.mpr hB)).ne, ?_⟩
  intro j ℓ v
  rcases le_or_gt j ℓ with hj|hj
  · rw [sliceFactor, ite_eq_left hj, ENNReal.ofReal_one, mul_one]
    exact (ha j _).trans (mul_le_mul_left (le_max_left _ _) _)
  · exact (hb j ℓ hj v).trans (mul_le_mul_left (mul_le_mul_left (le_max_right _ _) _) _)

end Strauss.Ten
