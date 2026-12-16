module

public import Strauss.Ten.TimeLift

/-! Bochner L¹ in Hˢ on arbitrary time intervals, in weighted Fourier coordinates. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal


namespace Strauss.Ten
open Strauss.Free



variable {n : ℕ} {σ : ℝ} {μ ν : Measure ℝ} {F : ℝ → L2 n}

theorem lowerSemicontinuous_eHsNorm (σ : ℝ) :
    LowerSemicontinuous (fun f : L2 n ↦ eHsNorm σ f) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.mpr fun b ↦ isSeqClosed_iff_isClosed.mp ?_
  intro u f hu h
  exact eHsNorm_fatou σ h (tendsto_const_nhds (x := b)) hu

theorem measurable_time_hs (hF : AEStronglyMeasurable F μ) (σ : ℝ) :
    AEMeasurable (fun t ↦ eHsNorm σ (F t)) μ := by
  let _ : MeasurableSpace (L2 n) := borel _
  let _ : BorelSpace (L2 n) := ⟨rfl⟩
  exact (lowerSemicontinuous_eHsNorm (n := n) σ).measurable.comp_aemeasurable hF.aemeasurable

def timeHs (σ : ℝ) (F : ℝ → L2 n) (μ : Measure ℝ) : ℝ≥0∞ :=
  eLpNorm (fun t ↦ eHsNorm σ (F t)) 1 μ

/-- Bochner integrability in the weighted Hilbert space, retaining a.e. membership. -/
def IntegrableHs (σ : ℝ) (F : ℝ → L2 n) (μ : Measure ℝ) : Prop :=
  (∀ᵐ t ∂μ, MemHs σ (F t)) ∧ Integrable (fun t ↦ hsValue σ (F t)) μ

theorem timeHs_eq (hF : ∀ᵐ t ∂μ, MemHs σ (F t))
    (hm : AEStronglyMeasurable (fun t ↦ hsValue σ (F t)) μ) :
    timeHs σ F μ = eLpNorm (fun t ↦ hsValue σ (F t)) 1 μ := by
  rw [timeHs,← eLpNorm_eNorm _ hm]
  exact eLpNorm_congr_ae (hF.mono fun _ ht ↦ (hsValue_enorm ht).symm)

theorem timeHs_ne_top (hF : IntegrableHs σ F μ) : timeHs σ F μ ≠ ⊤ := by
  rw [timeHs_eq hF.1 hF.2.aestronglyMeasurable]
  exact (memLp_one_iff_integrable.mpr hF.2).eLpNorm_ne_top

theorem integrable_of_integrableHs (hσ : 0 ≤ σ) (hF : IntegrableHs σ F μ) : Integrable F μ :=
  ((hsDown hσ).integrable_comp hF.2).congr
    (hF.1.mono fun _ ht ↦ hsDown_hsValue hσ ht)

theorem integrableHs_mono (hF : IntegrableHs σ F ν) (h : μ ≤ ν) : IntegrableHs σ F μ :=
  ⟨(ae_mono h) hF.1,hF.2.mono_measure h⟩

theorem ae_memHs_of_timeHs (h : timeHs σ F μ ≠ ⊤) : ∀ᵐ t ∂μ, MemHs σ (F t) :=
  (TauCeti.ae_lt_top_of_eLpNorm_ne_top one_ne_zero h).mono fun _ ht ↦
    (eHsNorm_lt_top_iff _ _).mp ht

theorem integrableHs_of_timeHs (h : timeHs σ F μ ≠ ⊤)
    (hm : AEStronglyMeasurable (fun t ↦ hsValue σ (F t)) μ) : IntegrableHs σ F μ := by
  have hF := ae_memHs_of_timeHs h
  rw [timeHs_eq hF hm] at h
  exact ⟨hF,memLp_one_iff_integrable.mp (lt_top_iff_ne_top.mpr h)⟩

end Strauss.Ten
