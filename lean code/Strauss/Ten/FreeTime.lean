module

public import Strauss.Ten.FreeCoordinates

/-! The time derivative of the free evolution, first on L² and then in H^σ. -/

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

theorem wave_initial (h k : L2 n) : wave 0 h k = h := by
  rw [wave_eq_propagators,waveCosPropagator_zero,waveSinPropagator_zero,zero_apply,
    ContinuousLinearMap.id_apply,add_zero]

theorem wave_derivative (he : HasLap h g) (k : L2 n) (t : ℝ) :
    HasDerivAt (fun r ↦ wave r h k) (wave t k g) t := by
  simp only [wave_eq_propagators]
  rw [add_comm (waveCosPropagator ℂ t k)]
  exact (hasDerivAt_waveCosPropagator_apply (f := h) (h := g) he t).add
    (hasDerivAt_waveSinPropagator_apply k t)

theorem wave_hs_derivative (hh : MemHs σ h) (hk : MemHs σ k) (hg : MemHs σ g)
    (he : HasLap h g) (t : ℝ) :
    HasDerivAt (fun r ↦ hsValue σ (wave r h k)) (hsValue σ (wave t k g)) t := by
  simp_rw [fun r ↦ (wave_hs r hh hk).2,(wave_hs t hk hg).2]
  exact ((fourierCLM ℂ (L2 n)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (wave_derivative (weighted_lap hh hg he) (weightedData σ k) t)

theorem free_timeTrace (hσ : 0 ≤ σ) (hh : MemHs (σ+1) h) (hk : MemHs σ k)
    (hg : MemHs σ g) (he : HasLap h g) (J : Set ℝ) :
    HasTimeTrace σ (fun t ↦ wave t h k) (fun t ↦ wave t k g) J :=
  ⟨fun t _ ↦ wave_hs_high t hh hk,
    fun t _ ↦ (wave_hs t (memHs_lower hσ hh) hk).1,
    fun t _ ↦ (wave_hs t hk hg).1,
    (wave_hs_high_continuous hh hk).continuousOn,
    (wave_hs_continuous hk hg).continuousOn,
    fun t _ ↦ (wave_hs_derivative (memHs_lower hσ hh) hk hg he t).hasDerivWithinAt⟩

end Strauss.Ten
