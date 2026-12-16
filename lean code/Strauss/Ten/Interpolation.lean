module

public import Strauss.Ten.Pointwise

/-! Integration of the pointwise derivative estimate and transport back to the real line. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal LineDeriv

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {k : ℕ} {s : ℝ}

theorem pointwise_power {j C : ℝ} (hj : 0 < j) (hjs : j < s) (hC : 0 < C)
    {v : ℕ → ℂ} {z : ℂ} (hv : weightedSquare (s-j) v < ⊤)
    (hz : Filter.Tendsto (fun N ↦ ∑ l ∈ Finset.range N, v l) Filter.atTop (nhds z))
    (hl : ∀ l, ‖v l‖ ≤ C * dyadic j l) :
    ENNReal.ofReal (‖z‖ ^ (2 * s / j)) ≤
      ENNReal.ofReal (pointConst s j C ^ (2 * s / j)) * weightedSquare (s-j) v := by
  have hs := hj.trans hjs
  have hp := pointConst_pos hj hjs hC
  have hB := weightedRoot_nonneg (s-j) v
  have h := Real.rpow_le_rpow (norm_nonneg _) (pointwise_interpolation hj hjs hC hv hz hl)
    (by positivity : 0 ≤ 2 * s / j)
  rw [Real.mul_rpow hp.le (Real.rpow_nonneg hB _), ← Real.rpow_mul hB,
    show j / s * (2 * s / j) = 2 by field_simp, Real.rpow_two] at h
  exact (ENNReal.ofReal_le_ofReal h).trans_eq
    (by rw [ENNReal.ofReal_mul (by positivity), weightedRoot_sq hv])

theorem derivPower_space (hk : 1 ≤ k) (hks : (k : ℝ) < s) (m : Fin k → Space n) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : 𝓢(Space n, ℂ), ‖u.toLp ⊤‖ ≤ 1 →
      ∫⁻ x, ENNReal.ofReal (‖(∂^{m} u) x‖ ^ (2 * s / k)) ≤
        ENNReal.ofReal C * eHsSq s (u.toLp 2) := by
  have hk' : 0 < (k : ℝ) := by positivity
  have hs := hk'.trans hks
  obtain ⟨C, hC, hc⟩ := smoothBlock_deriv_point m
  obtain ⟨D, hD, hd⟩ := derivSquare_le s m
  have hp := pointConst_pos hk' hks hC
  refine ⟨pointConst s k C ^ (2*s/k) * D, by positivity, fun u hu ↦ ?_⟩
  rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
  refine le_trans ?_ (mul_le_mul_right (hd u) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [derivSquare_ae hs.le m u] with x hx
  exact pointwise_power hk' hks hC (v := derivSeq m u x) hx
    (tendsto_smoothBlock_deriv m u x) (fun l ↦ hc l u hu x)

theorem lineLift_top_le (f : 𝓢(ℝ, ℂ)) (hf : ‖f.toLp ⊤‖ ≤ 1) :
    ‖(lineLift f).toLp ⊤‖ ≤ 1 := by
  rw [schwartz_top_le_iff _ zero_le_one] at hf ⊢
  exact fun x ↦ hf (lineCoord x)

theorem lineLift_derivPower (k : ℕ) (q : ℝ) (f : 𝓢(ℝ, ℂ)) :
    ∫⁻ x, ENNReal.ofReal (‖(∂^{fun _ : Fin k ↦ unitDir} (lineLift f)) x‖ ^ q) =
      derivPower k q f := by
  simp_rw [lineLift_iterated_apply]
  exact lineCoord.measurePreserving.lintegral_comp_emb lineCoord.toHomeomorph.measurableEmbedding
    (fun t ↦ ENNReal.ofReal (‖iteratedDeriv k (⇑f) t‖ ^ q))

theorem derivPower_strict (hk : 1 ≤ k) (hks : (k : ℝ) < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : 𝓢(ℝ, ℂ), ‖f.toLp ⊤‖ ≤ 1 →
      derivPower k (2 * s / k) f ≤ ENNReal.ofReal C * eHsSq s (f.toLp 2) := by
  obtain ⟨C, hC, hc⟩ := derivPower_space hk hks (fun _ : Fin k ↦ unitDir)
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  simpa only [lineLift_derivPower, lineLift_eHsSq] using hc (lineLift f) (lineLift_top_le f hf)

theorem derivPower_le (hk : 1 ≤ k) (hks : (k : ℝ) ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : 𝓢(ℝ, ℂ), ‖f.toLp ⊤‖ ≤ 1 →
      derivPower k (2 * s / k) f ≤ ENNReal.ofReal C * eHsSq s (f.toLp 2) := by
  rcases hks.eq_or_lt with rfl | h
  · refine ⟨1, one_pos, fun f _ ↦ ?_⟩
    rw [ENNReal.ofReal_one, one_mul]
    exact derivPower_endpoint hk f
  · exact derivPower_strict hk h

end Strauss.Ten
