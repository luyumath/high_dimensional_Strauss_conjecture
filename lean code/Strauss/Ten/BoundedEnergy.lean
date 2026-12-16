module

public import Strauss.Ten.BallEnergy

/-! The energy supremum in §5.3 is a genuine upper bound at every time. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free


variable {σ t T : ℝ} {h k g l : L2 10} {F : ℝ → L2 10}

theorem linear_energy_bdd (hσ : 0 ≤ σ) (hh : MemHs (σ+1) h) (hk : MemHs σ k)
    (hg : MemHs σ g) (he : HasLap h g) (hF : IntegrableHs σ F forwardTime) :
    BddAbove (range (fun t : Ici (0:ℝ) ↦
      hsNorm σ (linearVelocity g k F t) + hsGradNorm σ (linearField h k F t))) := by
  refine ⟨2 * (dataSize σ h k + (timeHs σ F forwardTime).toReal),?_⟩
  rintro _ ⟨t,rfl⟩
  exact linear_energy_at hσ hh hk hg he hF t.property

theorem energy_le_sup (hσ : 0 ≤ σ) (hh : MemHs (σ+1) h) (hk : MemHs σ k)
    (hg : MemHs σ g) (he : HasLap h g) (hF : IntegrableHs σ F forwardTime) (ht : 0 ≤ t) :
    hsNorm σ (linearVelocity g k F t) + hsGradNorm σ (linearField h k F t) ≤
    timeEnergy σ (linearField h k F) (linearVelocity g k F) :=
  le_ciSup (linear_energy_bdd hσ hh hk hg he hF) ⟨t,ht⟩

end Strauss.Ten
