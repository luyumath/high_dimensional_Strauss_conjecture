module

public import Strauss.Ten.SliceOverlap
public import Strauss.Ten.Vendor.TauCompat.MeasureTheory.Function.Lp.IteratedLite

/-! Counting measure on the translates, Lebesgue measure in the transverse coordinates. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

abbrev SliceBase (n : ℕ) := ℤ × Space n

def sliceMeasure (n : ℕ) : Measure (SliceBase n) :=
  (Measure.count : Measure ℤ).prod volume

instance sliceMeasure_sigmaFinite : SigmaFinite (sliceMeasure n) := by
  unfold sliceMeasure
  infer_instance

variable {r : ℝ≥0∞}

theorem eLpNorm_sliceMeasure {f : SliceBase n → ℝ≥0∞} (hf : Measurable f) (r : ℝ≥0∞) :
    eLpNorm f r (sliceMeasure n) =
      ENNReal.lqNorm r (fun k : ℤ ↦ eLpNorm (fun z : Space n ↦ f (k,z)) r volume) :=
  TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hf.aestronglyMeasurable

theorem sliceMeasure_rpow {f : SliceBase n → ℝ≥0∞} (hf : Measurable f)
    (hr : r ≠ 0) (ht : r ≠ ⊤) :
    eLpNorm f r (sliceMeasure n) ^ r.toReal =
      ∑' k : ℤ, ∫⁻ z : Space n, f (k,z) ^ r.toReal := by
  rw [eLpNorm_sliceMeasure hf, ENNReal.lqNorm_rpow hr ht]
  refine tsum_congr fun k ↦ ?_
  rw [eLpNorm_rpow_eq (g := fun z : Space n ↦ f (k,z)) (hf.comp measurable_prodMk_left).aestronglyMeasurable hr ht]
  simp only [eNorm_eq_self]

theorem measurable_eLpNorm_section {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure Y} [SFinite ν] {f : X → Y → ℂ} (hf : Measurable (Function.uncurry f))
    (r : ℝ≥0∞) : Measurable fun x ↦ eLpNorm (f x) r ν := by
  have he (x : X) : eLpNorm (f x) r ν = eLpNorm (fun y ↦ ‖Function.uncurry f (x,y)‖ₑ) r ν :=
    (eLpNorm_eNorm _ (hf.comp measurable_prodMk_left).aestronglyMeasurable).symm
  simp_rw [he]
  exact hf.eNorm.eLpNorm_prod_right

def sliceNorm (r : ℝ≥0∞) (u : SliceBase n → ℝ → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun w ↦ eLpNorm (u w) r volume) r (sliceMeasure n)

variable (i : Fin (n + 1))

def sliceWindow (η : ℝ → ℂ) (g : Space (n + 1) → ℂ) (w : SliceBase n) (y : ℝ) : ℂ :=
  η (y - w.1) * g (slicePoint i w.2 y)

def spatialWindow (η : ℝ → ℂ) (g : Space (n + 1) → ℂ) (k : ℤ) (x : Space (n + 1)) : ℂ :=
  η (x i - k) * g x

variable {η : ℝ → ℂ} {g : Space (n + 1) → ℂ}

theorem measurable_spatialWindow (hη : Measurable η) (hg : Measurable g) (k : ℤ) :
    Measurable (spatialWindow i η g k) :=
  (hη.comp ((PiLp.continuous_apply 2 _ i).measurable.sub measurable_const)).mul hg

theorem measurable_sliceWindow (hη : Measurable η) (hg : Measurable g) :
    Measurable (Function.uncurry (sliceWindow i η g)) := by
  have hcast : Measurable (fun p : SliceBase n × ℝ ↦ (p.1.1 : ℝ)) :=
    (measurable_of_countable (fun k : ℤ ↦ (k : ℝ))).comp (measurable_fst.comp measurable_fst)
  exact (hη.comp (measurable_snd.sub hcast)).mul
    (hg.comp ((measurable_slicePoint i).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))

theorem sliceWindow_eq (η : ℝ → ℂ) (g : Space (n + 1) → ℂ) (k : ℤ) (z : Space n) :
    sliceWindow i η g (k,z) = fun y ↦ spatialWindow i η g k (slicePoint i z y) := by
  funext y
  simp [sliceWindow, spatialWindow]

theorem sliceNorm_window_eq (hη : Measurable η) (hg : Measurable g)
    (hr : r ≠ 0) (ht : r ≠ ⊤) :
    sliceNorm r (sliceWindow i η g) =
      ENNReal.lqNorm r (fun k : ℤ ↦ eLpNorm (spatialWindow i η g k) r volume) := by
  rw [sliceNorm, eLpNorm_sliceMeasure
    (measurable_eLpNorm_section (measurable_sliceWindow i hη hg) r)]
  simp_rw [sliceWindow_eq, ← eLpNorm_slicePoint i (measurable_spatialWindow i hη hg _) hr ht]

theorem sliceNorm_window_bound (hη : Continuous η) (hc : HasCompactSupport η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ≥0∞}, 1 ≤ r → r ≠ ⊤ →
      ∀ {g : Space (n + 1) → ℂ}, Measurable g →
        sliceNorm r (sliceWindow i η g) ≤ ENNReal.ofReal C * eLpNorm g r volume := by
  obtain ⟨C,hC,ho⟩ := overlap_line hη hc
  refine ⟨C,hC,fun {r} hr ht {g} hg ↦ ?_⟩
  have hr0 := (zero_lt_one.trans_le hr).ne'
  have hw := measurable_spatialWindow i hη.measurable hg
  have he := eLpNorm_lqNorm_weighted_eq (μ := volume) (u := spatialWindow i η g)
    (fun _ ↦ 1) hr0 ht (fun k ↦ (hw k).aestronglyMeasurable)
  simp only [one_mul] at he
  rw [sliceNorm_window_eq i hη.measurable hg hr0 ht, ← he,
    ← eLpNorm_const_mul_enorm _ hg.aestronglyMeasurable r]
  refine eLpNorm_mono_eNorm
    (measurable_lqNorm_comp (fun k ↦ (hw k).eNorm) r).aestronglyMeasurable fun x ↦ ?_
  simp only [eNorm_eq_self, spatialWindow, eNorm_mul, mul_comm _ ‖g x‖ₑ,
    ENNReal.lqNorm_const_mul]
  exact mul_le_mul_right (ho hr (x i)) _

end Strauss.Ten
