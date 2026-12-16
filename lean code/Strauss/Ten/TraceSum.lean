module

public import Strauss.Ten.DuhamelTrace

/-! Addition of Sobolev traces in the same angular Fourier coordinates. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {σ t T : ℝ} {J : Set ℝ}
variable {h k g l : L2 n} {U V W Z F : ℝ → L2 n}

theorem memHs_lower (hσ : 0 ≤ σ) (hh : MemHs (σ+1) h) : MemHs σ h :=
  (memHs_iff hσ h).mpr (TemperedDistribution.MemSobolev.mono (le_add_of_nonneg_right zero_le_one)
    ((memHs_iff (add_nonneg hσ zero_le_one) h).mp hh))

theorem hsValue_add (hh : MemHs σ h) (hk : MemHs σ k) :
    hsValue σ (h+k) = hsValue σ h + hsValue σ k := by
  rw [hsValue_eq (memHs_add hh hk),hsValue_eq hh,hsValue_eq hk,hsLift_add]

theorem HasTimeTrace.add (hu : HasTimeTrace σ U V J) (hw : HasTimeTrace σ W Z J) :
    HasTimeTrace σ (U+W) (V+Z) J where
  high t ht := memHs_add (hu.high t ht) (hw.high t ht)
  low t ht := memHs_add (hu.low t ht) (hw.low t ht)
  velocity t ht := memHs_add (hu.velocity t ht) (hw.velocity t ht)
  continuous_high := (hu.continuous_high.add hw.continuous_high).congr
    (fun t ht ↦ hsValue_add (hu.high t ht) (hw.high t ht))
  continuous_velocity := (hu.continuous_velocity.add hw.continuous_velocity).congr
    (fun t ht ↦ hsValue_add (hu.velocity t ht) (hw.velocity t ht))
  derivative t ht := by
    rw [Pi.add_apply,hsValue_add (hu.velocity t ht) (hw.velocity t ht)]
    exact ((hu.derivative t ht).add (hw.derivative t ht)).congr
      (fun r hr ↦ hsValue_add (hu.low r hr) (hw.low r hr))
      (hsValue_add (hu.low t ht) (hw.low t ht))

end Strauss.Ten
