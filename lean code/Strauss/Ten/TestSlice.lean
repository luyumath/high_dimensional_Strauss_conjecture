module

public import Strauss.Ten.MixedFatou
public import Strauss.Ten.Vendor.TauCompat.MeasureTheory.Integral.CompactSlices

/-! Time slices of compact spacetime tests and all finite spatial dual exponents. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal


namespace Strauss.Ten
open Strauss.Free



variable {n : ℕ} {φ : ℝ × Space n → ℂ}

theorem test_zero_off (t : ℝ)
    (x : Space n) (hx : x ∉ Prod.snd '' tsupport φ) : φ (t,x) = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hx ⟨(t,x),h,rfl⟩

variable (hφ : Continuous φ) (hc : HasCompactSupport φ)
include hφ hc

theorem testSlice_mem (r : ℝ≥0∞) (t : ℝ) :
    MemLp (fun x ↦ φ (t,x)) r volume := by
  refine (hφ.comp (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport ?_
  exact HasCompactSupport.intro (hc.image continuous_snd) (test_zero_off (φ := φ) t)

def testSlice (r : ℝ≥0∞) (t : ℝ) : Lp ℂ r (volume : Measure (Space n)) :=
  (testSlice_mem hφ hc r t).toLp _

theorem testSlice_ae (r : ℝ≥0∞) (t : ℝ) :
    testSlice hφ hc r t =ᵐ[volume] fun x ↦ φ (t,x) :=
  (testSlice_mem hφ hc r t).coeFn_toLp

theorem testSlice_continuous {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ⊤) :
    Continuous (testSlice hφ hc r) :=
  Lp.continuous_of_ae_eq_of_continuous_uncurry hr (Φ := fun t x ↦ φ (t,x)) hφ
    (hc.image continuous_snd) (test_zero_off (φ := φ)) (testSlice_ae hφ hc r)

theorem testSlice_compact {r : ℝ≥0∞} [Fact (1 ≤ r)] :
    HasCompactSupport (testSlice hφ hc r) :=
  Lp.hasCompactSupport_of_ae_eq_of_hasCompactSupport_uncurry
    (Φ := fun t x ↦ φ (t,x)) hc (testSlice_ae hφ hc r)

theorem testSlice_mixed (a : ℝ≥0∞) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ⊤) :
    waveMixed (testSlice hφ hc 2) a r volume ≠ ⊤ := by
  have hm : MemLp (testSlice hφ hc r) a volume :=
    (testSlice_continuous hφ hc hr).memLp_of_hasCompactSupport (testSlice_compact hφ hc)
  have he (t : ℝ) : eLpNorm (testSlice hφ hc 2 t) r volume = ‖testSlice hφ hc r t‖ₑ := by
    rw [Lp.eNorm_def]
    exact eLpNorm_congr_ae ((testSlice_ae hφ hc 2 t).trans (testSlice_ae hφ hc r t).symm)
  simp_rw [waveMixed,he]
  rw [eLpNorm_eNorm _ hm.aestronglyMeasurable]
  exact hm.eLpNorm_ne_top

end Strauss.Ten
