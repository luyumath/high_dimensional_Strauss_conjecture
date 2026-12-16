module

public import Strauss.Ten.OpIntegral

/-! Sobolev coordinates for both convolutions on a fixed finite time interval. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set TauCeti

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {σ t T τ : ℝ}
variable {F : ℝ → L2 n}

def duhamelVelocity (F : ℝ → L2 n) := opIntegral (waveCosPropagator ℂ) F

theorem duhamelVelocity_eq (F : ℝ → L2 n) (t : ℝ) :
    duhamelVelocity F t = ∫ τ in (0:ℝ)..t, waveCosPropagator ℂ (t-τ) (F τ) := rfl

theorem duhamelVelocity_zero (F : ℝ → L2 n) : duhamelVelocity F 0 = 0 := by
  rw [duhamelVelocity_eq,intervalIntegral.integral_same]

theorem duhamel_opIntegral (F : ℝ → L2 n) :
    duhamel F = opIntegral (waveSinPropagator ℂ) F := funext (duhamel_def F)

theorem gain_bound_on (r : ℝ) (hr : r ∈ Icc 0 T) : ‖gainOp (n := n) r‖ ≤ gainBound T :=
  gainOp_bound ((abs_of_nonneg hr.1).trans_le hr.2)

theorem sin_bound_on (r : ℝ) (hr : r ∈ Icc 0 T) : ‖sinOp (n := n) r‖ ≤ T :=
  (sinOp_bound r).trans ((abs_of_nonneg hr.1).trans_le hr.2)

theorem cos_bound_on (r : ℝ) (_hr : r ∈ Icc 0 T) : ‖cosOp (n := n) r‖ ≤ 1 :=
  cosOp_bound _

theorem duhamel_gain (hσ : 0 ≤ σ) (hF : IntegrableHs σ F (closedTime 0 T))
    (ht : t ∈ Icc 0 T) :
    MemHs (σ+1) (duhamel F t) ∧
    hsValue (σ+1) (duhamel F t) = opIntegral gainOp (fun τ ↦ hsValue σ (F τ)) t := by
  rw [duhamel_opIntegral]
  exact opIntegral_hs (add_nonneg hσ zero_le_one) continuous_gainOp gain_bound_on
    (fun r _ hk ↦ waveSin_gain r hk) hF ht

theorem duhamel_hs (hσ : 0 ≤ σ) (hF : IntegrableHs σ F (closedTime 0 T))
    (ht : t ∈ Icc 0 T) :
    MemHs σ (duhamel F t) ∧
    hsValue σ (duhamel F t) = opIntegral sinOp (fun τ ↦ hsValue σ (F τ)) t := by
  rw [duhamel_opIntegral]
  exact opIntegral_hs hσ continuous_sinOp sin_bound_on
    (fun r _ hk ↦ waveSin_hs r hk) hF ht

theorem duhamelVelocity_hs (hσ : 0 ≤ σ) (hF : IntegrableHs σ F (closedTime 0 T))
    (ht : t ∈ Icc 0 T) :
    MemHs σ (duhamelVelocity F t) ∧
    hsValue σ (duhamelVelocity F t) = opIntegral cosOp (fun τ ↦ hsValue σ (F τ)) t :=
  opIntegral_hs hσ continuous_cosOp cos_bound_on (fun r _ hk ↦ waveCos_hs r hk) hF ht

theorem continuousOn_duhamel_gain (hσ : 0 ≤ σ) (hT : 0 ≤ T)
    (hF : IntegrableHs σ F (closedTime 0 T)) :
    ContinuousOn (fun t ↦ hsValue (σ+1) (duhamel F t)) (Icc 0 T) :=
  (continuousOn_opIntegral continuous_gainOp (gainBound_nonneg hT) gain_bound_on hF.2).congr
    (fun _ ht ↦ (duhamel_gain hσ hF ht).2)

theorem continuousOn_duhamelVelocity_hs (hσ : 0 ≤ σ) (hF : IntegrableHs σ F (closedTime 0 T)) :
    ContinuousOn (fun t ↦ hsValue σ (duhamelVelocity F t)) (Icc 0 T) :=
  (continuousOn_opIntegral continuous_cosOp zero_le_one cos_bound_on hF.2).congr
    (fun _ ht ↦ (duhamelVelocity_hs hσ hF ht).2)

end Strauss.Ten
