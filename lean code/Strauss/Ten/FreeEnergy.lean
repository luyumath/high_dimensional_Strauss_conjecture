module

public import Strauss.Ten.SineEnergy
public import Strauss.Ten.DataScale

/-! Time-uniform free gradient and velocity estimates in §5.3(3). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open TauCeti

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {σ t T : ℝ} {h k g : L2 n} {F : ℝ → L2 n}

theorem waveSin_gradient (hk : MemHs σ k) (t : ℝ) :
    hsGradNorm σ (waveSinPropagator ℂ t k) ≤ hsNorm σ k := by
  rw [hsGradNorm,gradValue,(waveSin_gain t hk).2,← hsValue_norm hk]
  exact grad_gain_le _ _

theorem free_gradient_le (hh : MemHs (σ+1) h) (hk : MemHs σ k) (t : ℝ) :
    hsGradNorm σ (wave t h k) ≤ dataSize σ h k := by
  rw [wave_eq_propagators,dataSize]
  have hc := (waveCos_hs t hh).1
  exact (hsGradNorm_add_le hc (waveSin_gain t hk).1).trans
    (add_le_add ((hsGradNorm_le hc).trans (waveCos_hs_bound t hh)) (waveSin_gradient hk t))

theorem free_velocity_le (hh : MemHs (σ+1) h) (hk : MemHs σ k)
    (hg : MemHs σ g) (he : HasLap h g) (t : ℝ) :
    hsNorm σ (wave t k g) ≤ dataSize σ h k := by
  obtain ⟨hm,hm'⟩ := waveSin_hs t hg
  have hsin : hsNorm σ (waveSinPropagator ℂ t g) ≤ hsNorm (σ+1) h := by
    rw [← hsValue_norm hm,hm']
    exact (sin_lap_le hh hg he t).trans (hsGradNorm_le hh)
  rw [wave_eq_propagators,dataSize,add_comm (hsNorm (σ+1) h)]
  exact (hsNorm_add_le (waveCos_hs t hk).1 hm).trans (add_le_add (waveCos_hs_bound t hk) hsin)

end Strauss.Ten
