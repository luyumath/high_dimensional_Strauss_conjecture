module

public import Strauss.Ten.TestDerivative
public import Strauss.Ten.Vendor.PDE.Analysis.Calculus.Prod.SliceDerivative
public import Strauss.Ten.Vendor.PDE.Analysis.Calculus.Laplacian.Slices

/-! Time derivative and spatial Laplacian of the whole-space tests in §1.5. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open scoped ContDiff

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ : ℝ × Space n → E}

def testDt (φ : ℝ × Space n → E) (z : ℝ × Space n) : E :=
  deriv (fun t ↦ φ (t,z.2)) z.1

def testLap (φ : ℝ × Space n → E) (z : ℝ × Space n) : E :=
  Δ (fun x ↦ φ (z.1,x)) z.2

def testBox (φ : ℝ × Space n → E) : ℝ × Space n → E :=
  testDt (testDt φ) - testLap φ

theorem testDt_point (hφ : ContDiff ℝ ∞ φ) (t : ℝ) (x : Space n) :
    HasDerivAt (fun τ ↦ φ (τ,x)) (testDt φ (t,x)) t :=
  (((hφ.comp (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable
    (by simp)) t).hasDerivAt

theorem testDt_smooth (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (testDt φ) := by
  apply contDiff_infty.mpr
  intro m
  have hf : ContDiff ℝ ∞ (fun z : Space n × ℝ ↦ φ (z.2,z.1)) :=
    hφ.comp (contDiff_snd.prodMk contDiff_fst)
  have hswap : ContDiff ℝ (m : ℕ∞ω) (fun z : ℝ × Space n ↦ (z.2,z.1)) :=
    contDiff_snd.prodMk contDiff_fst
  have h := PDE.contDiff_deriv_prod_snd (m := m) (hf.of_le (by norm_num))
  exact h.comp hswap

private theorem smooth_swapped {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (op : (D → E) → D → E) (h : ∀ f : D × ℝ → E, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ (fun z : D × ℝ ↦ op (fun x ↦ f (x,z.2)) z.1))
    {ψ : ℝ × D → E} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (fun z : ℝ × D ↦ op (fun x ↦ ψ (z.1,x)) z.2) := by
  have hf : ContDiff ℝ ∞ (fun z : D × ℝ ↦ ψ (z.2,z.1)) :=
    hψ.comp (contDiff_snd.prodMk contDiff_fst)
  have hs : ContDiff ℝ ∞ (fun z : ℝ × D ↦ (z.2,z.1)) :=
    contDiff_snd.prodMk contDiff_fst
  exact (h _ hf).comp hs

theorem testLap_smooth (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (testLap φ) := by
  refine smooth_swapped Laplacian.laplacian ?_ hφ
  intro f hf
  exact contDiff_infty.mpr fun m ↦
    PDE.contDiff_laplacian_prod_firstSlice (m := m) (hf.of_le (by norm_num))

theorem testBox_smooth (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (testBox φ) :=
  (testDt_smooth (testDt_smooth hφ)).sub (testLap_smooth hφ)

theorem testDt_compact (hc : HasCompactSupport φ) : HasCompactSupport (testDt φ) := by
  apply HasCompactSupport.intro hc
  intro z hz
  have he : (fun t ↦ φ (t,z.2)) =ᶠ[𝓝 z.1] (fun _ ↦ (0 : E)) :=
    (notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto
      (continuous_id.prodMk continuous_const).continuousAt
  rw [testDt,he.deriv_eq,deriv_const]

theorem testLap_compact (hc : HasCompactSupport φ) : HasCompactSupport (testLap φ) := by
  apply HasCompactSupport.intro hc
  intro z hz
  have he : (fun x ↦ φ (z.1,x)) =ᶠ[𝓝 z.2] (fun _ ↦ (0 : E)) :=
    (notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto
      (continuous_const.prodMk continuous_id).continuousAt
  rw [testLap,(InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds,
    InnerProductSpace.laplacian_const,Pi.zero_apply]

theorem testBox_compact (hc : HasCompactSupport φ) : HasCompactSupport (testBox φ) :=
  (testDt_compact (testDt_compact hc)).sub (testLap_compact hc)

end Strauss.Ten
