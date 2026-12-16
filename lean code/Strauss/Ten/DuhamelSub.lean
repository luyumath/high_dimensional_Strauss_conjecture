module

public import Strauss.Ten.LinearSum

/-! Subtracting two responses with the same data, on the half-line or on a smaller time set. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {t : ℝ}

theorem duhamel_sub {F G : ℝ → L2 n} (hF : IntervalIntegrable F volume 0 t)
    (hG : IntervalIntegrable G volume 0 t) :
    duhamel F t - duhamel G t = duhamel (F-G) t := by
  have hf := duhamel_integrable (F := F-G) (hF.sub hG)
  have hg := duhamel_integrable hG
  simp_rw [wave_zero_data_left] at hf hg
  have h := TauCeti.waveDuhamelSolution_add (G₁ := F-G) (G₂ := G) 0 0 0 0 hf hg
  rw [zero_add,sub_add_cancel] at h
  exact sub_eq_iff_eq_add.mpr h

theorem linearField_sub (h k : L2 10) {F G : ℝ → L2 10}
    (hF : IntervalIntegrable F volume 0 t) (hG : IntervalIntegrable G volume 0 t) :
    linearField h k F t - linearField h k G t = duhamel (F-G) t := by
  rw [linearField_eq,linearField_eq,Pi.add_apply,Pi.add_apply,add_sub_add_left_eq_sub]
  exact duhamel_sub hF hG

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3) {μ ν : Measure ℝ}


theorem response_sub_le {C₀ : ℝ} (hc : LowBound p h₂ h₃ C₀)
    {v w : TenPath p h₂ h₃} {U V H : ℝ → L2 10}
    (hv : AEStronglyMeasurable v μ) (hw : AEStronglyMeasurable w μ)
    (hu : Represents μ v U) (hz : Represents μ w V)
    (hμ : μ ≤ forwardTime) (hH : Integrable H forwardTime)
    (he : U - V =ᵐ[μ] duhamel H) :
    eLpNorm (v-w) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C₀ * eLpNorm H 1 forwardTime := by
  have hr : Represents μ (v-w) (duhamel H) := by
    filter_upwards [represents_sub hu hz,he] with t ht he'
    rwa [← he']
  rw [represents_eLpNorm hr (hv.sub hw)]
  exact (waveMixed_mono hμ _ _ _).trans (hc H hH)

theorem linear_response_sub {C₀ : ℝ} (hc : LowBound p h₂ h₃ C₀)
    {v w : TenPath p h₂ h₃} {h k : L2 10} {F G : ℝ → L2 10}
    (hv : AEStronglyMeasurable v forwardTime) (hw : AEStronglyMeasurable w forwardTime)
    (hu : Represents forwardTime v (linearField h k F))
    (hz : Represents forwardTime w (linearField h k G))
    (hF : Integrable F forwardTime) (hG : Integrable G forwardTime) :
    eLpNorm (v-w) (ENNReal.ofReal p) forwardTime ≤
      ENNReal.ofReal C₀ * eLpNorm (F-G) 1 forwardTime :=
  response_sub_le p h₂ h₃ hc hv hw hu hz le_rfl (hF.sub hG)
    (ae_restrict_of_forall_mem measurableSet_Ici fun _ ht ↦
      linearField_sub h k (source_interval hF ht) (source_interval hG ht))

end Strauss.Ten
