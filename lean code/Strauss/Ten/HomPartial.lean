module

public import Strauss.Ten.BandTail
public import Strauss.Ten.Vendor.TauCompat.Analysis.Fourier.MultiplierReconstruction
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred

/-! Dominated Fourier reconstruction on the exact closed windows of 5.A9. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal


namespace Strauss.Ten
open Strauss.Free



theorem homSymbol_mem_top (j : ℤ) :
    MemLp (fun η ↦ (homSymbol j η : ℂ)) ⊤ volume := by
  refine memLp_top_of_bound
    (Complex.continuous_ofReal.comp (homSymbol_continuous j)).aestronglyMeasurable 1
    (.of_forall fun η ↦ ?_)
  simpa only [Complex.norm_real,Real.norm_eq_abs] using homSymbol_abs j η

def homMultiplier (j : ℤ) : Lp ℂ ⊤ (volume : Measure (Space 10)) :=
  (homSymbol_mem_top j).toLp _

theorem homPart_eq_multiplier (j : ℤ) (f : L2 10) :
    homPart j f = Lp.fourierMultiplierCLM ℂ (homMultiplier j) f := by
  apply (Lp.fourierTransformₗᵢ (Space 10) ℂ).injective
  apply Lp.ext
  exact (homPart_fourier j f).trans
    (Lp.coeFn_fourier_fourierMultiplierCLM_toLp f (homSymbol_mem_top j)).symm

theorem homSymbol_sum_le (l : ℕ) (η : Space 10) :
    ‖∑ j ∈ bandWindow l, (homSymbol j η : ℂ)‖ ≤ 1 := by
  rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,bandWindow,
    ← Finset.Ioc_sub_one_left_eq_Icc]
  unfold homSymbol
  rw [scalarCut.sum_littlewoodPaley_Ioc (by omega)]
  exact abs_sub_le_of_nonneg_of_le scalarCut.nonneg scalarCut.le_one
    scalarCut.nonneg scalarCut.le_one

theorem homSymbol_sum_tendsto :
    ∀ᵐ η ∂volume, Tendsto (fun l ↦ ∑ j ∈ bandWindow l, (homSymbol j η : ℂ)) atTop (𝓝 1) := by
  filter_upwards [Measure.ae_ne volume 0] with η hη
  simpa only [Function.comp_def,Complex.ofReal_sum,Complex.ofReal_one] using
    (Complex.continuous_ofReal.tendsto _).comp ((homSymbol_hasSum hη).comp bandWindow_tendsto)

def homPartial (f : L2 10) (l : ℕ) : L2 10 := ∑ j ∈ bandWindow l, homPart j f

theorem homPartial_tendsto (f : L2 10) : Tendsto (homPartial f) atTop (𝓝 f) := by
  unfold homPartial
  simp_rw [homPart_eq_multiplier]
  exact Lp.tendsto_sum_fourierMultiplierCLM_of_tendsto (m := homMultiplier)
    (ψ := fun j η ↦ (homSymbol j η : ℂ)) (fun j ↦ (homSymbol_mem_top j).coeFn_toLp)
      bandWindow homSymbol_sum_le homSymbol_sum_tendsto f

end Strauss.Ten
