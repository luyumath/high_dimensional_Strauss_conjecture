module

public import Strauss.Ten.FreeEnergy
public import Strauss.Ten.SourceEnergy
public import Strauss.Ten.RealVelocity

/-! Uniform energy in positive time for the full linear expression in §5.3(3). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free

variable {σ t T : ℝ} {h k g l : L2 10} {F : ℝ → L2 10}

def timeEnergy (σ : ℝ) (U V : ℝ → L2 10) :=
  ⨆ t : Ici (0:ℝ), hsNorm σ (V t) + hsGradNorm σ (U t)

theorem linear_energy_at (hσ : 0 ≤ σ) (hh : MemHs (σ+1) h) (hk : MemHs σ k)
    (hg : MemHs σ g) (he : HasLap h g) (hF : IntegrableHs σ F forwardTime)
    (ht : 0 ≤ t) :
    hsNorm σ (linearVelocity g k F t) + hsGradNorm σ (linearField h k F t) ≤
      2 * (dataSize σ h k + (timeHs σ F forwardTime).toReal) := by
  have hf := hF.restrict_time t
  have hmem : t ∈ Icc 0 t := ⟨ht,le_rfl⟩
  obtain ⟨hb,hc⟩ := duhamel_energy hσ hF ht
  have hp := hsGradNorm_add_le (wave_hs_high t hh hk) (duhamel_gain hσ hf hmem).1
  have hv := hsNorm_add_le (wave_hs t hk hg).1 (duhamelVelocity_hs hσ hf hmem).1
  rw [linearVelocity,linearField_eq,Pi.add_apply,two_mul]
  exact add_le_add (hv.trans (add_le_add (free_velocity_le hh hk hg he t) hc))
    (hp.trans (add_le_add (free_gradient_le hh hk t) hb))

theorem linear_energy (hσ : 0 ≤ σ) (hh : MemHs (σ+1) h) (hk : MemHs σ k)
    (hg : MemHs σ g) (he : HasLap h g) (hF : IntegrableHs σ F forwardTime) :
    timeEnergy σ (linearField h k F) (linearVelocity g k F) ≤
      2 * (dataSize σ h k + (timeHs σ F forwardTime).toReal) := by
  let _ : Nonempty (Ici (0:ℝ)) := ⟨⟨0,le_rfl⟩⟩
  exact ciSup_le fun t ↦ linear_energy_at hσ hh hk hg he hF t.property

end Strauss.Ten
