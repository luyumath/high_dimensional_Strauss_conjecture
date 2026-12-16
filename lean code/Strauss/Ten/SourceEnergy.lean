module

public import Strauss.Ten.SineEnergy

/-! Uniform control of the retarded gradient and velocity by the L¹H^σ norm alone. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {σ t T : ℝ} {h k g : L2 n} {F : ℝ → L2 n}

theorem duhamel_gradValue (hσ : 0 ≤ σ) (hF : IntegrableHs σ F (closedTime 0 T))
    (ht : t ∈ Icc 0 T) :
    gradValue σ (duhamel F t) =
      opIntegral (fun r ↦ gradOp ∘L gainOp r) (fun τ ↦ hsValue σ (F τ)) t := by
  rw [gradValue,(duhamel_gain hσ hF ht).2,opIntegral,
    ← gradOp.intervalIntegral_comp_comm
      (opInterval_integrable continuous_gainOp gain_bound_on hF.2 ht)]
  rfl

theorem energy_integral_bound {L : ℝ → L2 n →L[ℂ] L2 n} (hb : ∀ r ∈ Icc 0 t, ‖L r‖ ≤ 1)
    (hF : IntegrableHs σ F forwardTime) (ht : 0 ≤ t) :
    ‖opIntegral L (fun τ ↦ hsValue σ (F τ)) t‖ ≤ (timeHs σ F forwardTime).toReal := by
  have hf := hF.restrict_time t
  have hm : t ∈ Icc 0 t := ⟨ht,le_rfl⟩
  have h := opIntegral_bound hb hf.2 hm
  rw [one_mul,integral_hsValue_norm hf hm] at h
  exact (h.trans (integral_hsNorm_le hf hm)).trans
    (ENNReal.toReal_mono (timeHs_ne_top hF) (eLpNorm_mono_measure _ (closedTime_forward le_rfl)))

theorem duhamel_energy (hσ : 0 ≤ σ) (hF : IntegrableHs σ F forwardTime) (ht : 0 ≤ t) :
    hsGradNorm σ (duhamel F t) ≤ (timeHs σ F forwardTime).toReal ∧
    hsNorm σ (duhamelVelocity F t) ≤ (timeHs σ F forwardTime).toReal := by
  have hf := hF.restrict_time t
  have hm : t ∈ Icc 0 t := ⟨ht,le_rfl⟩
  obtain ⟨hv,he⟩ := duhamelVelocity_hs hσ hf hm
  rw [hsGradNorm,duhamel_gradValue hσ hf hm,← hsValue_norm hv,he]
  exact ⟨energy_integral_bound (L := fun r ↦ gradOp ∘L gainOp r)
    (fun r _ ↦ grad_gain_bound r) hF ht,energy_integral_bound cos_bound_on hF ht⟩

end Strauss.Ten
