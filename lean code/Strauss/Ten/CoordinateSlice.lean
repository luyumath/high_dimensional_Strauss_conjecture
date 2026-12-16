module

public import Strauss.Ten.SliceSum

/-! The coordinate slice estimate of §5.1, including its counting and Lebesgue integrals. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

variable {σ : ℝ} {r : ℝ≥0∞} [Fact (1 ≤ r)]

def smoothLpFamily (r : ℝ≥0∞) [Fact (1 ≤ r)] (v : 𝓢(Space n, ℂ)) (j : ℕ) : SpatialLp n r :=
  (smoothBlock j v).toLp r

theorem distribBlock_smoothFamily (r : ℝ≥0∞) [Fact (1 ≤ r)] (v : 𝓢(Space n, ℂ)) (j : ℕ) :
    distribBlock j (v : 𝓢'(Space n, ℂ)) = (smoothLpFamily r v j : 𝓢'(Space n, ℂ)) := by
  rw [smoothLpFamily, Lp.toTemperedDistribution_toLp_eq, distribBlock_smooth]

def smoothBesov (σ : ℝ) (r : ℝ≥0∞) [Fact (1 ≤ r)] (v : 𝓢(Space n, ℂ)) : ℝ≥0∞ :=
  eFreqNorm σ (fun ℓ ↦ ‖smoothLpFamily r v ℓ‖ₑ)

theorem smoothBesov_sq (σ : ℝ) (r : ℝ≥0∞) [Fact (1 ≤ r)] (v : 𝓢(Space n, ℂ)) :
    smoothBesov σ r v ^ 2 = eBlockSum σ (smoothLpFamily r v) :=
  eFreqNorm_sq_lp _ _

theorem memBesov_iff_freq {u : 𝓢'(Space n, ℂ)} (g : ℕ → SpatialLp n r)
    (hg : ∀ j, distribBlock j u = (g j : 𝓢'(Space n, ℂ))) :
    MemBesov σ r u ↔ eFreqNorm σ (fun j ↦ ‖g j‖ₑ) < ⊤ := by
  rw [memBesov_iff_of_blocks hg, mem_weightedFamily_iff, ← eFreqNorm_sq_lp, sq]
  refine ⟨fun h ↦ ?_, fun h ↦ ENNReal.mul_lt_top h h⟩
  by_contra! e
  rw [top_unique e] at h
  simp at h

theorem memBesov_smooth_iff (σ : ℝ) (r : ℝ≥0∞) [Fact (1 ≤ r)] (v : 𝓢(Space n, ℂ)) :
    MemBesov σ r (v : 𝓢'(Space n, ℂ)) ↔ smoothBesov σ r v < ⊤ := by
  exact memBesov_iff_freq (smoothLpFamily r v) (distribBlock_smoothFamily r v)

variable (i : Fin (n+1)) {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)

theorem sliceBesov_eq (v : 𝓢(Space (n+1), ℂ)) (w : SliceBase n) :
    sliceBesov i hη hc r σ v w = smoothBesov σ r (lineLift (sliceTest i hη hc v w)) := rfl

theorem sliceBlock_series (ht : r ≠ ⊤) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (v : 𝓢(Space (n+1), ℂ)) (j : ℕ),
      eLpNorm (sliceBlockNorm i hη hc r j v) r (sliceMeasure n) ≤
        ∑' ℓ, A * ENNReal.ofReal (sliceFactor j ℓ) * ‖smoothLpFamily r v ℓ‖ₑ := by
  obtain ⟨A,hA,ha⟩ := sliceBlock_bound i hη hc ht
  refine ⟨A,hA,fun v j ↦ ?_⟩
  refine (sliceBlockTotal_tsum i hη hc ht j v).trans (tsum_le_tsum fun ℓ ↦ ?_)
  unfold sliceBlockTotal smoothLpFamily
  exact ha j ℓ v

theorem coordinate_slice (hs : 0 < σ) (hs' : σ < 4) (hr : 2 ≤ r) (ht : r ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : 𝓢(Space (n+1), ℂ),
      eLpNorm (sliceBesov i hη hc r σ v) r (sliceMeasure n) ≤
        ENNReal.ofReal C * smoothBesov σ r v := by
  obtain ⟨A,hA,ha⟩ := sliceBlock_series i hη hc ht
  let D := A * ENNReal.ofReal (freqConst σ)
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top
  refine ⟨D.toReal + 1, by positivity, fun v ↦ ?_⟩
  unfold sliceBesov smoothBesov
  have h := mixed_slice_le (μ := sliceMeasure n) hs hs' hr ht
    (fun ℓ ↦ ‖smoothLpFamily r v ℓ‖ₑ) (fun j ↦ sliceBlockNorm i hη hc r j v) A
    (ha v)
  have hd : D ≤ ENNReal.ofReal (D.toReal + 1) :=
    (ENNReal.ofReal_toReal hD).symm.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  refine le_trans h ?_
  exact mul_le_mul_left hd _

theorem coordinate_slice_integral (hs : 0 < σ) (hs' : σ < 4) (hr : 2 ≤ r) (ht : r ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : 𝓢(Space (n+1), ℂ),
      (∑' k : ℤ, ∫⁻ z : Space n, smoothBesov σ r (lineLift (sliceTest i hη hc v (k,z)))
        ^ r.toReal) ^ (1 / r.toReal) ≤ ENNReal.ofReal C * smoothBesov σ r v := by
  obtain ⟨C,hC,h⟩ := coordinate_slice i hη hc hs hs' hr ht
  refine ⟨C,hC,fun v ↦ ?_⟩
  have hr0 : r ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 2) hr).ne'
  simp_rw [← sliceBesov_eq]
  rw [← sliceMeasure_rpow (measurable_sliceBesov i hη hc r σ v) hr0 ht, one_div,
    ENNReal.rpow_rpow_inv (ENNReal.toReal_pos hr0 ht).ne']
  exact h v

end Strauss.Ten
