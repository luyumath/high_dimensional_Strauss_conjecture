module

public import Strauss.Ten.Window
public import Mathlib.Algebra.Order.Interval.Set.Group

/-! Tonelli and the disjoint horizontal cells in the slice argument. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

theorem lintegral_unit_cells (g : ℝ → ℝ≥0∞) :
    ∫⁻ y, g y = ∑' k : ℤ, ∫⁻ y in unitCell k, g y := by
  have he := lintegral_iUnion (μ := (volume : Measure ℝ)) (s := unitCell)
    (fun _ ↦ measurableSet_Ico) (Set.pairwise_disjoint_Ico_intCast ℝ) g
  rwa [show ⋃ k, unitCell k = univ from iUnion_Ico_intCast ℝ, Measure.restrict_univ] at he

theorem lintegral_sliceMeasure {g : SliceBase n → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w, g w ∂(sliceMeasure n) = ∑' k : ℤ, ∫⁻ z : Space n, g (k,z) := by
  rw [sliceMeasure, lintegral_prod _ hg.aemeasurable, lintegral_count]

variable (i : Fin (n+1))

theorem lintegral_slice_cells {g : Space (n+1) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x = ∑' k : ℤ, ∫⁻ z : Space n, ∫⁻ y in unitCell k, g (slicePoint i z y) := by
  rw [lintegral_slicePoint i hg]
  have hm (k : ℤ) : Measurable fun z : Space n ↦ ∫⁻ y in unitCell k, g (slicePoint i z y) :=
    (hg.comp (measurable_slicePoint i)).lintegral_prod_right'
  rw [← lintegral_tsum (fun k ↦ (hm k).aemeasurable)]
  exact lintegral_congr fun z ↦ lintegral_unit_cells _

theorem lintegral_localized_eq {g : Space (n+1) → ℝ≥0∞} (hg : Measurable g)
    (b : SliceBase n → ℝ → ℝ≥0∞)
    (he : ∀ w, ∀ y ∈ unitCell w.1, b w y = g (slicePoint i w.2 y)) :
    ∫⁻ x, g x = ∑' k : ℤ, ∫⁻ z : Space n, ∫⁻ y in unitCell k, b (k,z) y := by
  rw [lintegral_slice_cells i hg]
  exact tsum_congr fun k ↦ lintegral_congr fun z ↦
    setLIntegral_congr_fun measurableSet_Ico (fun y hy ↦ (he (k,z) y hy).symm)

theorem lintegral_localized_le {b : SliceBase n → ℝ → ℝ≥0∞}
    (hb : Measurable (Function.uncurry b)) :
    (∑' k : ℤ, ∫⁻ z : Space n, ∫⁻ y in unitCell k, b (k,z) y) ≤
      ∫⁻ w, ∫⁻ y, b w y ∂volume ∂(sliceMeasure n) := by
  rw [lintegral_sliceMeasure (Measurable.lintegral_prod_right hb)]
  exact tsum_le_tsum fun k ↦ lintegral_mono fun z ↦ setLIntegral_le_lintegral _ _

def localPower (p : ℝ) (v : 𝓢(Space (n+1), ℂ)) (w : SliceBase n) : ℝ → ℂ :=
  powerValue p ∘ ⇑(localSlice i v w)

theorem measurable_localPower {p : ℝ} (hp : 0 < p) (v : 𝓢(Space (n+1), ℂ)) :
    Measurable (Function.uncurry (localPower i p v)) :=
  (powerValue_continuous hp).measurable.comp (measurable_sliceWindow i
    window_smooth.continuous.measurable v.continuous.measurable)

theorem power_cells {p : ℝ} (hp : 0 < p) (v : 𝓢(Space (n+1), ℂ)) :
    (∫⁻ x, ‖powerValue p (v x)‖ₑ ^ 2) =
      ∑' k : ℤ, ∫⁻ z : Space n, ∫⁻ y in unitCell k, ‖localPower i p v (k,z) y‖ₑ ^ 2 := by
  have hm := (powerValue_continuous hp).measurable.comp v.continuous.measurable
  refine lintegral_localized_eq i (hm.eNorm.pow_const 2)
    (fun w y ↦ ‖localPower i p v w y‖ₑ ^ 2) (fun w y hy ↦ ?_)
  have h' : y ∈ Icc (w.1:ℝ) (w.1+5) := ⟨hy.1,by linarith [hy.2]⟩
  simp only [localPower, Function.comp_apply, localSlice_eq i v w h']

theorem fourth_cells {p : ℝ} (hp : 0 < p) (v : 𝓢(Space (n+1), ℂ))
    {h : ℝ} (hh : h ∈ Ioo (0:ℝ) 1) :
    (∫⁻ x, ‖Rd.higherDiff 4 (h • EuclideanSpace.single i 1) (powerValue p ∘ ⇑v) x‖ₑ ^ 2) =
      ∑' k : ℤ, ∫⁻ z : Space n, ∫⁻ y in unitCell k,
        ‖Rd.higherDiff 4 h (localPower i p v (k,z)) y‖ₑ ^ 2 := by
  have hm := Rd.measurable_higherDiff ((powerValue_continuous hp).measurable.comp
    v.continuous.measurable) 4 (h • EuclideanSpace.single i 1)
  refine lintegral_localized_eq i (hm.eNorm.pow_const 2)
    (fun w y ↦ ‖Rd.higherDiff 4 h (localPower i p v w) y‖ₑ ^ 2) (fun w y hy ↦ ?_)
  rw [localPower, localSlice_fourth i v w p hy hh]

end Strauss.Ten
