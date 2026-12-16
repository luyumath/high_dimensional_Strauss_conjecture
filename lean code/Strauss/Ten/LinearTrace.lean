module

public import Strauss.Ten.FreeTime
public import Strauss.Ten.TenMild

/-! The two traces of the linear formula and their initial values in §5.3(3). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set TauCeti

namespace Strauss.Ten
open Strauss.Free

variable {σ t T : ℝ} {h k g l : L2 10} {F : ℝ → L2 10}

/-- The first argument is the spatial Laplacian of the displacement. -/
def linearVelocity (g k : L2 10) (F : ℝ → L2 10) (t : ℝ) :=
  wave t k g + duhamelVelocity F t

theorem linearVelocity_eq (g k : L2 10) (F : ℝ → L2 10) (t : ℝ) :
    linearVelocity g k F t = wave t k g +
      ∫ τ in (0:ℝ)..t, waveCosPropagator ℂ (t-τ) (F τ) := rfl

theorem linear_timeTrace (hσ : 0 ≤ σ) (hh : MemHs (σ+1) h) (hk : MemHs σ k)
    (hg : MemHs σ g) (he : HasLap h g) (hF : IntegrableHs σ F forwardTime)
    (hT : 0 < T) :
    HasTimeTrace σ (linearField h k F) (linearVelocity g k F) (Icc 0 T) := by
  rw [linearField_eq]
  exact (free_timeTrace hσ hh hk hg he _).add (duhamelTrace hσ hT (hF.restrict_time T)).1

theorem linear_initial (h k g : L2 10) (F : ℝ → L2 10) :
    linearField h k F 0 = h ∧ linearVelocity g k F 0 = k := by
  rw [linearField_eq,Pi.add_apply,linearVelocity,wave_initial,wave_initial,
    duhamel_zero,duhamelVelocity_zero,add_zero,add_zero]
  exact ⟨rfl,rfl⟩

theorem integral_timeTrace (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)
    {v : TenPath p h₂ h₃} (hh : MemHs (s p h₂ h₃+1) h) (hk : MemHs (s p h₂ h₃) k)
    (hg : MemHs (s p h₂ h₃) g) (he : HasLap h g)
    (hv : IsIntegralPath p h₂ h₃ h k v forwardTime) (hT : 0 < T) :
    HasTimeTrace (s p h₂ h₃) (iterateField p h₂ h₃ h k v)
      (linearVelocity g k (pathForce p h₂ h₃ v)) (Icc 0 T) :=
  linear_timeTrace (ten_s_pos p h₂ h₃).le hh hk hg he (integral_forcing p h₂ h₃ hv).1 hT

end Strauss.Ten
