module

public import Strauss.Ten.GainBound
public import Strauss.Ten.SymbolOp

/-! The sine and cosine operators acting on weighted Fourier coordinates. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open TauCeti

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {σ t T τ : ℝ}

theorem continuous_gainSymbol (t : ℝ) : Continuous (gainSymbol (n := n) t) :=
  (Complex.continuous_ofReal.comp (continuous_weight 1)).mul (continuous_waveSinSymbol t)

theorem gainSymbol_mem (t : ℝ) : MemLp (gainSymbol (n := n) t) ⊤ volume :=
  memLp_top_of_bound (continuous_gainSymbol t).aestronglyMeasurable (gainBound |t|)
    (.of_forall (gainSymbol_bound le_rfl))

def gainOp (t : ℝ) : L2 n →L[ℂ] L2 n := symbolOp (gainSymbol_mem t)
def cosOp (t : ℝ) : L2 n →L[ℂ] L2 n := symbolOp (memLp_waveCosSymbol t)
def sinOp (t : ℝ) : L2 n →L[ℂ] L2 n := symbolOp (memLp_waveSinSymbol t)

theorem gainOp_ae (t : ℝ) (u : L2 n) :
    ⇑(gainOp t u) =ᵐ[volume] fun η ↦ gainSymbol t η * u η :=
  symbolOp_ae _ _

theorem cosOp_ae (t : ℝ) (u : L2 n) :
    ⇑(cosOp t u) =ᵐ[volume] fun η ↦ waveCosSymbol t η * u η :=
  symbolOp_ae _ _

theorem sinOp_ae (t : ℝ) (u : L2 n) :
    ⇑(sinOp t u) =ᵐ[volume] fun η ↦ waveSinSymbol t η * u η :=
  symbolOp_ae _ _

theorem gainOp_bound (ht : |t| ≤ T) : ‖gainOp (n := n) t‖ ≤ gainBound T :=
  symbolOp_bound _ (gainSymbol_bound ht)

theorem cosOp_bound (t : ℝ) : ‖cosOp (n := n) t‖ ≤ 1 :=
  symbolOp_bound _ (norm_waveCosSymbol_le t)

theorem sinOp_bound (t : ℝ) : ‖sinOp (n := n) t‖ ≤ |t| :=
  symbolOp_bound _ (norm_waveSinSymbol_le t)

theorem continuous_sinOp : Continuous (fun z : ℝ × L2 n ↦ sinOp z.1 z.2) :=
  symbolOp_joint memLp_waveSinSymbol (fun η ↦ continuous_waveSinSymbol_uncurry.comp
    (continuous_id.prodMk (continuous_const (y := η)))) continuous_abs norm_waveSinSymbol_le

theorem continuous_cosOp : Continuous (fun z : ℝ × L2 n ↦ cosOp z.1 z.2) :=
  symbolOp_joint memLp_waveCosSymbol (fun η ↦ continuous_waveCosSymbol_uncurry.comp
    (continuous_id.prodMk (continuous_const (y := η)))) continuous_const norm_waveCosSymbol_le

theorem continuous_gainOp : Continuous (fun z : ℝ × L2 n ↦ gainOp z.1 z.2) := by
  refine symbolOp_joint gainSymbol_mem ?_ (b := fun s ↦ gainBound |s|) ?_
    (fun s ↦ gainSymbol_bound (t := s) le_rfl)
  · intro η
    exact continuous_const.mul (continuous_waveSinSymbol_uncurry.comp
      (continuous_id.prodMk (continuous_const (y := η))))
  · unfold gainBound
    fun_prop

end Strauss.Ten
