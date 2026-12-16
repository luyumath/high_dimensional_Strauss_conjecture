module

public import Strauss.Ten.UnitAdjoint
public import Strauss.Ten.Vendor.TauCompat.MeasureTheory.Function.Lp.Duality
public import Strauss.Ten.Vendor.TauCeti.MeasureTheory.Function.Lp.Integral.Functional

/-! Minkowski's inequality for the spatial norm of a complex L²-valued Bochner integral. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter TauCeti
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


theorem inner_spatial {r q : ℝ≥0∞} [r.HolderConjugate q] (u v : L2 n) :
    ‖inner ℂ u v‖ₑ ≤ eLpNorm u r volume * eLpNorm v q volume := by
  rw [L2.inner_def]
  exact enorm_integral_inner_le

theorem complex_minkowski {μ : Measure ℝ} {r q : ℝ≥0∞} [r.HolderConjugate q] (hr : r ≠ ⊤)
    {u : ℝ → L2 n} (hu : Integrable u μ) :
    eLpNorm (∫ t, u t ∂μ : L2 n) r volume ≤ ∫⁻ t, eLpNorm (u t) r volume ∂μ := by
  apply AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_inner_simpleFunc_le
    (𝕜 := ℂ) (q' := q) hr (Lp.aestronglyMeasurable _)
  intro g hg
  have hg₂ : MemLp g 2 volume := (SimpleFunc.memLp_iff_integrable two_ne_zero
    ENNReal.ofNat_ne_top).mpr hg
  let v : L2 n := hg₂.toLp g
  have he : (⇑v) =ᵐ[volume] g := hg₂.coeFn_toLp
  have hi : (∫ x, inner ℂ ((∫ t, u t ∂μ : L2 n) x) (g x)) =
      inner ℂ (∫ t, u t ∂μ) v := by
    rw [L2.inner_def]
    exact integral_congr_ae (he.symm.mono fun _ h ↦ congrArg _ h)
  rw [hi,← eLpNorm_congr_ae he,← inner_conj_symm,RCLike.eNorm_conj]
  have hm := hu.aestronglyMeasurable.aemeasurable_eLpNorm_Lp
    (Measure.AbsolutelyContinuous.rfl) r
  rw [← lintegral_mul_const'' _ hm]
  change ‖innerSL ℂ v (∫ t, u t ∂μ)‖ₑ ≤ _
  rw [← (innerSL ℂ v).integral_comp_comm hu]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t ↦ ?_)
  change ‖inner ℂ v (u t)‖ₑ ≤ _
  rw [← inner_conj_symm,RCLike.eNorm_conj]
  exact inner_spatial _ _

end Strauss.Ten
