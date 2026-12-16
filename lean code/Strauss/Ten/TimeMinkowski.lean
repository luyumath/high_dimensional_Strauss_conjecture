module

public import Strauss.Ten.RetardedTime
public import Strauss.Ten.Vendor.PDE.Analysis.MeasureTheory.Integral.Minkowski

/-! Minkowski in time for an a.e. strongly measurable L²-valued retarded integrand. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal


namespace Strauss.Ten
open Strauss.Free



theorem time_minkowski {μ ν : Measure ℝ} [SigmaFinite μ] [SFinite ν]
    {f : ℝ × ℝ → ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p) (hf : AEMeasurable f (μ.prod ν)) :
    eLpNorm (fun t ↦ ∫⁻ τ, f (t,τ) ∂ν) (ENNReal.ofReal p) μ ≤
      ∫⁻ τ, eLpNorm (fun t ↦ f (t,τ)) (ENNReal.ofReal p) μ ∂ν := by
  have he := hf.ae_eq_mk
  have hs := (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae_eq_comp he
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
    ((ENNReal.eLpNorm_lintegral_le (μ := μ) (ν := ν) hp hf.measurable_mk).trans_eq
      (lintegral_congr_ae ?_))
  · exact (Measure.ae_ae_of_ae_prod he).mono fun t ht ↦ lintegral_congr_ae ht
  · exact (Measure.ae_ae_of_ae_prod hs).mono fun τ hτ ↦ eLpNorm_congr_ae (hτ.mono fun _ e ↦ e.symm)

variable {n : ℕ} {μ ν : Measure ℝ} [SigmaFinite μ] [SFinite ν]
  {p : ℝ} {r : ℝ≥0∞}

theorem waveMixed_integral {G : ℝ × ℝ → L2 n} (hp : 1 ≤ p) (hr₁ : 1 ≤ r) (hr : r ≠ ⊤)
    (hg : AEStronglyMeasurable G (μ.prod ν))
    (hi : ∀ᵐ t ∂μ, Integrable (fun τ ↦ G (t,τ)) ν) :
    waveMixed (fun t ↦ ∫ τ, G (t,τ) ∂ν) (ENNReal.ofReal p) r μ ≤
      ∫⁻ τ, waveMixed (fun t ↦ G (t,τ)) (ENNReal.ofReal p) r μ ∂ν := by
  have he := hg.aemeasurable_eLpNorm_Lp Measure.AbsolutelyContinuous.rfl r
  refine le_trans ?_ (time_minkowski hp he)
  refine eLpNorm_mono_eNorm_ae
    (measurable_spatial hg.integral_prod_right' r).aestronglyMeasurable ?_
  filter_upwards [hi] with t ht
  simp only [eNorm_eq_self]
  have : r.HolderConjugate r.conjExponent := .conjExponent hr₁
  exact complex_minkowski (q := r.conjExponent) hr ht

end Strauss.Ten
