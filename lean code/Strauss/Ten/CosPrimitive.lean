module

public import Strauss.Ten.TraceForcing
public import Strauss.Ten.Vendor.TauCompat.Wave436.Analysis.PDE.Wave.SinDerivative

/-! Integration of the cosine family on L² and in the Sobolev coordinates of 5.A11. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set TauCeti

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ}

theorem integral_waveCos (k : L2 n) (t : ℝ) :
    (∫ r in (0:ℝ)..t, waveCosPropagator ℂ r k) = waveSinPropagator ℂ t k := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hasDerivAt_waveSinPropagator_apply k r)
    ((continuous_waveCosPropagator_apply k).intervalIntegrable 0 t),
    waveSinPropagator_zero,zero_apply,sub_zero]

theorem cosOp_fourier (t : ℝ) (k : L2 n) :
    cosOp t k = 𝓕 (waveCosPropagator ℂ t (𝓕⁻ k : L2 n)) := by
  apply Lp.ext
  filter_upwards [cosOp_ae t k,coeFn_fourier_waveCosPropagator t (𝓕⁻ k : L2 n)]
    with η he hC
  rw [he,hC,fourier_fourierInv_eq,smul_eq_mul]

theorem sinOp_fourier (t : ℝ) (k : L2 n) :
    sinOp t k = 𝓕 (waveSinPropagator ℂ t (𝓕⁻ k : L2 n)) := by
  apply Lp.ext
  filter_upwards [sinOp_ae t k,coeFn_fourier_waveSinPropagator t (𝓕⁻ k : L2 n)]
    with η he hB
  rw [he,hB,fourier_fourierInv_eq,smul_eq_mul]

theorem integral_cosOp (k : L2 n) (t : ℝ) :
    (∫ r in (0:ℝ)..t, cosOp r k) = sinOp t k := by
  simp_rw [cosOp_fourier,sinOp_fourier]
  have h := (fourierCLM ℂ (L2 n)).intervalIntegral_comp_comm (μ := volume)
    ((continuous_waveCosPropagator_apply (𝓕⁻ k : L2 n)).intervalIntegrable 0 t)
  rw [integral_waveCos] at h
  exact h

end Strauss.Ten
