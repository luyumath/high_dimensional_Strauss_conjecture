module

public import Strauss.Ten.FreqMixed
public import Strauss.Ten.Vendor.FunctionSpaces.Analysis.Lp.CoordinateSlices
public import Strauss.Ten.Vendor.TauCompat.Analysis.InnerProductSpace.Insert

/-! Euclidean slices, Tonelli and equality of mixed norms with the spatial norm. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

variable (i : Fin (n + 1))

def slicePoint (z : Space n) (y : ℝ) : Space (n + 1) :=
  WithLp.toLp 2 (i.insertNth y (WithLp.ofLp z))

@[simp] theorem slicePoint_same (z : Space n) (y : ℝ) : slicePoint i z y i = y :=
  by simp [slicePoint]

@[simp] theorem slicePoint_succAbove (z : Space n) (y : ℝ) (j : Fin n) :
    slicePoint i z y (i.succAbove j) = z j :=
  by simp [slicePoint]

theorem slicePoint_add (z : Space n) (y h : ℝ) :
    slicePoint i z (y + h) = slicePoint i z y + h • EuclideanSpace.single i 1 := by
  simpa [slicePoint] using
    EuclideanSpace.toLp_insertNth_eq_add_sub_smul_single i y (y + h) (WithLp.ofLp z)

theorem measurable_slicePoint : Measurable fun p : Space n × ℝ ↦ slicePoint i p.1 p.2 :=
  (PiLp.volume_preserving_toLp (Fin (n + 1))).measurable.comp
    ((Rd.measurable_insertNth i).comp
      (((PiLp.volume_preserving_ofLp (Fin n)).measurable.comp measurable_fst).prodMk measurable_snd))

theorem lintegral_slicePoint {g : Space (n + 1) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x = ∫⁻ z : Space n, ∫⁻ y : ℝ, g (slicePoint i z y) := by
  have h := hg.comp (PiLp.volume_preserving_toLp (Fin (n + 1))).measurable
  refine ((PiLp.volume_preserving_toLp (Fin (n + 1))).lintegral_comp hg).symm.trans ?_
  refine (Rd.lintegral_eq_lintegral_slices i h.aemeasurable).trans ?_
  exact ((PiLp.volume_preserving_ofLp (Fin n)).lintegral_comp
    (h.comp (Rd.measurable_insertNth i)).lintegral_prod_right').symm

variable {r : ℝ≥0∞}

theorem measurable_eLpNorm_slicePoint {g : Space (n + 1) → ℂ} (hg : Measurable g)
    (hr : r ≠ 0) (ht : r ≠ ⊤) :
    Measurable fun z : Space n ↦ eLpNorm (fun y ↦ g (slicePoint i z y)) r volume :=
  (Rd.measurable_eLpNorm_slices
    (hg.comp (PiLp.volume_preserving_toLp (Fin (n + 1))).measurable) hr ht i).comp
      (PiLp.volume_preserving_ofLp (Fin n)).measurable

theorem eLpNorm_slicePoint {g : Space (n + 1) → ℂ} (hg : Measurable g)
    (hr : r ≠ 0) (ht : r ≠ ⊤) :
    eLpNorm g r volume =
      eLpNorm (fun z : Space n ↦ eLpNorm (fun y ↦ g (slicePoint i z y)) r volume) r volume := by
  have h := hg.comp (PiLp.volume_preserving_toLp (Fin (n + 1))).measurable
  refine (eLpNorm_comp_measurePreserving hg.aestronglyMeasurable
    (PiLp.volume_preserving_toLp (Fin (n + 1)))).symm.trans ?_
  refine (Rd.eLpNorm_eq_eLpNorm_slices h hr ht i).trans ?_
  exact (eLpNorm_comp_measurePreserving (Rd.measurable_eLpNorm_slices h hr ht i).aestronglyMeasurable
    (PiLp.volume_preserving_ofLp (Fin n))).symm

end Strauss.Ten
