module

public import Strauss.Ten.RegLimit
public import Strauss.Ten.Vendor.FSCompat.MeasureTheory.Fatou

/-! Fatou's lemma for angular Sobolev energy along Fourier subsequences in Lemma 5.A5. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def hsDensity (s : ℝ) (f : FourierL2 V) (η : V) : ℝ :=
  weight s η ^ 2 * ‖(𝓕 f : FourierL2 V) η‖ ^ 2

theorem aesm_hsDensity (s : ℝ) (f : FourierL2 V) :
    AEStronglyMeasurable (hsDensity s f) volume := by
  exact ((continuous_weight s).pow 2).aestronglyMeasurable.mul
    ((Lp.aestronglyMeasurable (𝓕 f : FourierL2 V)).norm.pow 2)

theorem eHsSq_eq_density (s : ℝ) (f : FourierL2 V) :
    eHsSq s f = eLpNorm (hsDensity s f) 1 volume := by
  rw [eLpNorm_one_eq_lintegral_eNorm (aesm_hsDensity _ _), eHsSq]
  refine lintegral_congr fun η ↦ ?_
  rw [hsDensity, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem fourier_ae_subsequence {u : ℕ → FourierL2 V} {f : FourierL2 V}
    (hu : Tendsto u atTop (𝓝 f)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ η ∂volume,
      Tendsto (fun i ↦ (𝓕 (u (φ i)) : FourierL2 V) η) atTop (𝓝 ((𝓕 f : FourierL2 V) η)) := by
  have hF : Tendsto (fun i ↦ (𝓕 (u i) : FourierL2 V)) atTop (𝓝 (𝓕 f : FourierL2 V)) :=
    (fourierCLM ℂ (FourierL2 V)).continuous.continuousAt.tendsto.comp hu
  exact (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae

theorem eHsSq_fatou (s : ℝ) {u : ℕ → FourierL2 V} {f : FourierL2 V}
    (hu : Tendsto u atTop (𝓝 f)) {B : ℕ → ℝ≥0∞} {b : ℝ≥0∞}
    (hB : Tendsto B atTop (𝓝 b)) (hb : ∀ i, eHsSq s (u i) ≤ B i) :
    eHsSq s f ≤ b := by
  obtain ⟨φ,hφ,h⟩ := fourier_ae_subsequence hu
  rw [eHsSq_eq_density]
  refine eLpNorm_le_of_ae_tendsto_of_tendsto (fun i ↦ aesm_hsDensity s (u (φ i)))
    ?_ (hB.comp hφ.tendsto_atTop) (fun i ↦ ?_)
  · filter_upwards [h] with η hη
    exact (hη.norm.pow 2).const_mul (weight s η ^ 2)
  · rw [← eHsSq_eq_density]
    exact hb (φ i)

theorem memHs_of_uniform_eHsSq (s : ℝ) {u : ℕ → FourierL2 V} {f : FourierL2 V}
    (hu : Tendsto u atTop (𝓝 f)) {b : ℝ≥0∞}
    (hfin : b < ⊤) (hb : ∀ i, eHsSq s (u i) ≤ b) :
    MemHs s f ∧ eHsSq s f ≤ b := by
  have he := eHsSq_fatou s hu tendsto_const_nhds hb
  exact ⟨(eHsSq_lt_top_iff s f).mp (he.trans_lt hfin), he⟩

end Strauss.Ten
