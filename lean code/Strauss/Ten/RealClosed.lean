module

public import Strauss.Ten.TenPaths
public import Strauss.Ten.Vendor.TauCeti.MeasureTheory.Function.Lp.AeMem

/-! The real-valued classes form a closed subset at both levels of the iteration space. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {r a : ℝ≥0∞} {μ ν : Measure ℝ}

theorem isClosed_AEReal (n : ℕ) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    IsClosed {f : SpatialLp n r | AEReal (⇑f)} :=
  Lp.isClosed_setOf_ae_mem (C := {z : ℂ | z.im = 0})
    (isClosed_eq Complex.continuous_im continuous_const)

theorem isClosed_realPath (r a : ℝ≥0∞) [Fact (1 ≤ r)] [Fact (1 ≤ a)] (μ : Measure ℝ) :
    IsClosed {v : Lp (SpatialLp 10 r) a μ | realPath (⇑v) μ} :=
  Lp.isClosed_setOf_ae_mem (isClosed_AEReal 10 r)

theorem AEReal_add {f g : SpatialLp n r} (hf : AEReal (⇑f)) (hg : AEReal (⇑g)) :
    AEReal (⇑(f+g)) := by
  filter_upwards [Lp.coeFn_add f g,hf,hg] with x he hx hy
  rw [he,Pi.add_apply,Complex.add_im,hx,hy,add_zero]

theorem AEReal_zero (n : ℕ) (r : ℝ≥0∞) : AEReal (⇑(0 : SpatialLp n r)) := by
  filter_upwards [Lp.coeFn_zero ℂ r (volume : Measure (Space n))] with x hx
  rw [hx,Pi.zero_apply,Complex.zero_im]

variable {v w : ℝ → SpatialLp 10 r}

theorem realPath_congr (hv : realPath v μ) (he : v =ᵐ[μ] w) : realPath w μ := by
  filter_upwards [hv,he] with t ht he'
  rwa [← he']

theorem realPath_mono (hv : realPath v ν) (hle : μ ≤ ν) : realPath v μ := (ae_mono hle) hv

theorem realPath_zero (r : ℝ≥0∞) (μ : Measure ℝ) : realPath (0 : ℝ → SpatialLp 10 r) μ :=
  .of_forall fun _ ↦ AEReal_zero 10 r

theorem represents_real {U : ℝ → L2 10} (h : Represents μ v U) (hU : realPath U μ) :
    realPath v μ := by
  filter_upwards [h,hU] with t he ht
  exact ht.congr he.symm

end Strauss.Ten
