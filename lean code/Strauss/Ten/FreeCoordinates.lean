module

public import Strauss.Ten.TraceSum

/-! Conjugating the free propagators and the Laplacian by the angular Sobolev weight. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set TauCeti

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ} {σ t T : ℝ} {J : Set ℝ}
variable {h k g l : L2 n} {U V W Z F : ℝ → L2 n}


def weightedData (σ : ℝ) (h : L2 n) : L2 n := 𝓕⁻ (hsValue σ h)

theorem weighted_lap (hh : MemHs σ h) (hg : MemHs σ g) (he : HasLap h g) :
    HasLap (weightedData σ h) (weightedData σ g) := by
  rw [HasLap,Lp.laplacian_toTemperedDistribution_eq_iff,weightedData,weightedData,
    fourier_fourierInv_eq,fourier_fourierInv_eq]
  filter_upwards [hsValue_ae hh,hsValue_ae hg,
    (Lp.laplacian_toTemperedDistribution_eq_iff h g).mp he] with η h₁ h₂ h₃
  rw [h₁,h₂,h₃,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem wave_hs (t : ℝ) (hh : MemHs σ h) (hk : MemHs σ k) :
    MemHs σ (wave t h k) ∧
    hsValue σ (wave t h k) = 𝓕 (wave t (weightedData σ h) (weightedData σ k)) := by
  obtain ⟨hc,ec⟩ := waveCos_hs t hh
  obtain ⟨hb,eb⟩ := waveSin_hs t hk
  rw [wave_eq_propagators,wave_eq_propagators,hsValue_add hc hb,ec,eb,
    cosOp_fourier,sinOp_fourier,FourierTransform.fourier_add]
  exact ⟨memHs_add hc hb,rfl⟩

theorem wave_hs_continuous (hh : MemHs σ h) (hk : MemHs σ k) :
    Continuous (fun t ↦ hsValue σ (wave t h k)) := by
  simp_rw [fun t ↦ (wave_hs t hh hk).2]
  exact (fourierCLM ℂ (L2 n)).continuous.comp (continuous_wave_L2 _ _)

theorem wave_hs_high (t : ℝ) (hh : MemHs (σ+1) h) (hk : MemHs σ k) :
    MemHs (σ+1) (wave t h k) := by
  rw [wave_eq_propagators]
  exact memHs_add (waveCos_hs t hh).1 (waveSin_gain t hk).1

theorem wave_hs_high_continuous (hh : MemHs (σ+1) h) (hk : MemHs σ k) :
    Continuous (fun t ↦ hsValue (σ+1) (wave t h k)) := by
  simp_rw [wave_eq_propagators,fun t ↦ hsValue_add (waveCos_hs t hh).1 (waveSin_gain t hk).1]
  exact (continuous_hs_cos hh).add (continuous_hs_gain hk)

end Strauss.Ten
