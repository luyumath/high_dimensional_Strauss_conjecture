module

public import Strauss.Ten.TraceOp

/-! The propagators in Sobolev coordinates and the two operator bounds in 5.A11. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open TauCeti

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {σ t T τ : ℝ}

variable {f k z : L2 n}

theorem hsValue_norm (hf : MemHs σ f) : ‖hsValue σ f‖ = hsNorm σ f := by
  rw [hsValue_eq hf,hsNorm_eq hf]

theorem hsValue_of_ae (hz : ⇑z =ᵐ[volume] fun η ↦
    (weight σ η : ℂ) * (𝓕 f : L2 n) η) :
    MemHs σ f ∧ hsValue σ f = z := by
  have hf : MemHs σ f := (Lp.memLp z).ae_eq hz
  exact ⟨hf,Lp.ext ((hsValue_ae hf).trans hz.symm)⟩

theorem waveCos_hs (t : ℝ) (hk : MemHs σ k) :
    MemHs σ (waveCosPropagator ℂ t k) ∧
    hsValue σ (waveCosPropagator ℂ t k) = cosOp t (hsValue σ k) := by
  apply hsValue_of_ae
  filter_upwards [cosOp_ae t (hsValue σ k),hsValue_ae hk,
    coeFn_fourier_waveCosPropagator t k] with η he hη hC
  rw [he,hη,hC,smul_eq_mul,mul_left_comm]

theorem waveSin_hs (t : ℝ) (hk : MemHs σ k) :
    MemHs σ (waveSinPropagator ℂ t k) ∧
    hsValue σ (waveSinPropagator ℂ t k) = sinOp t (hsValue σ k) := by
  apply hsValue_of_ae
  filter_upwards [sinOp_ae t (hsValue σ k),hsValue_ae hk,
    coeFn_fourier_waveSinPropagator t k] with η he hη hB
  rw [he,hη,hB,smul_eq_mul,mul_left_comm]

theorem waveSin_gain (t : ℝ) (hk : MemHs σ k) :
    MemHs (σ+1) (waveSinPropagator ℂ t k) ∧
    hsValue (σ+1) (waveSinPropagator ℂ t k) = gainOp t (hsValue σ k) := by
  apply hsValue_of_ae
  filter_upwards [gainOp_ae t (hsValue σ k),hsValue_ae hk,
    coeFn_fourier_waveSinPropagator t k] with η he hη hB
  rw [he,hη,hB,smul_eq_mul,gainSymbol,weight_add,Complex.ofReal_mul]
  ring

theorem waveSin_hs_bound (ht : |t| ≤ T) (hk : MemHs σ k) :
    hsNorm (σ+1) (waveSinPropagator ℂ t k) ≤ Real.sqrt 2 * (1+T) * hsNorm σ k := by
  obtain ⟨hm,he⟩ := waveSin_gain t hk
  rw [← hsValue_norm hm,he,← hsValue_norm hk]
  exact (gainOp t).le_of_opNorm_le (gainOp_bound ht) _

theorem waveCos_hs_bound (t : ℝ) (hk : MemHs σ k) :
    hsNorm σ (waveCosPropagator ℂ t k) ≤ hsNorm σ k := by
  obtain ⟨hm,he⟩ := waveCos_hs t hk
  rw [← hsValue_norm hm,he,← hsValue_norm hk]
  exact ((cosOp t).le_of_opNorm_le (cosOp_bound t) _).trans_eq (one_mul _)

theorem continuous_hs_gain (hk : MemHs σ k) :
    Continuous (fun t ↦ hsValue (σ+1) (waveSinPropagator ℂ t k)) := by
  simp_rw [fun t ↦ (waveSin_gain t hk).2]
  have hc : Continuous (fun t : ℝ ↦ (t,hsValue σ k)) := continuous_id.prodMk continuous_const
  simpa only [Function.comp_def] using (continuous_gainOp (n := n)).comp hc

theorem continuous_hs_cos (hk : MemHs σ k) :
    Continuous (fun t ↦ hsValue σ (waveCosPropagator ℂ t k)) := by
  simp_rw [fun t ↦ (waveCos_hs t hk).2]
  have hc : Continuous (fun t : ℝ ↦ (t,hsValue σ k)) := continuous_id.prodMk continuous_const
  simpa only [Function.comp_def] using (continuous_cosOp (n := n)).comp hc

end Strauss.Ten
