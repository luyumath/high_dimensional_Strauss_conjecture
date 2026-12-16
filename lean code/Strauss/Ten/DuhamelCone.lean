module

public import Strauss.Ten.RadiusWave
public import Strauss.Ten.TraceDifference

/-! The exterior projection in the retarded integral, Lemma 5.A11. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {R t T τ σ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {h k : L2 n} {F : ℝ → L2 n}

variable [Fact (0 < n)]

theorem wave_lag_radius (hR : 0 < R) (hτ : τ ∈ Icc 0 t)
    (hf : InRadius (R+τ) (⇑k)) :
    InRadius (R+t) (⇑(wave (t-τ) 0 k)) := by
  have hw := wave_radius (add_pos_of_pos_of_nonneg hR hτ.1) (radius_zero _) hf
    (sub_nonneg.mpr hτ.2)
  rwa [add_assoc,add_sub_cancel] at hw

theorem duhamel_radius_of_integrable (hR : 0 < R) (hF : Integrable F (closedTime 0 T))
    (hs : ∀ᵐ τ ∂closedTime 0 T, InRadius (R+τ) (⇑(F τ))) (ht : t ∈ Icc 0 T) :
    InRadius (R+t) (⇑(duhamel F t)) := by
  have hI := duhamel_integrable (interval_of_closed hF ht)
  rw [← exterior_eq_zero,duhamel_wave,← (exterior (n := n) (p := 2) (R+t)).intervalIntegral_comp_comm hI,
    interval_eq_closed _ ht.1]
  apply integral_eq_zero_of_ae
  have hτ : ∀ᵐ τ ∂closedTime 0 t, τ ∈ Icc 0 t := ae_restrict_mem measurableSet_Icc
  filter_upwards [ae_mono (closedTime_mono le_rfl ht.2) hs,hτ] with τ h₁ h₂
  exact exterior_eq_zero.mpr (wave_lag_radius hR h₂ h₁)

theorem duhamel_radius (hσ : 0 ≤ σ) (hR : 0 < R) (hF : IntegrableHs σ F (closedTime 0 T))
    (hs : ∀ᵐ τ ∂closedTime 0 T, InRadius (R+τ) (⇑(F τ))) (ht : t ∈ Icc 0 T) :
    InRadius (R+t) (⇑(duhamel F t)) :=
  duhamel_radius_of_integrable hR (integrable_of_integrableHs hσ hF) hs ht

end Strauss.Ten
