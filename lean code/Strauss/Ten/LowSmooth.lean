module

public import Strauss.Ten.LowDeriv
public import Strauss.Ten.Vendor.TauCeti.Analysis.Calculus.ContDiff.Convolution
public import Strauss.Ten.Vendor.TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-! A smooth representative of every partial sum. No boundedness of the original function is assumed. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {r q : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)]

theorem smooth_convolution_top (K : 𝓢(Space n, ℂ)) (g : SpatialLp n ⊤) :
    ContDiff ℝ ∞ (MeasureTheory.convolution (⇑K) (⇑g) (ContinuousLinearMap.lsmul ℂ ℂ) volume) := by
  have h := contDiff_convolution_left_of_dominated
    (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (K.smooth ⊤)
    (fun j _ ↦ K.exists_integrable_norm_iteratedFDeriv_add_le j)
    (Lp.aestronglyMeasurable g) (Lp.ae_norm_le_norm_top g)
  exact h

theorem lowSum_smooth (ht : r ≠ ⊤) (N : ℕ) (v : SpatialLp n r) :
    ∃ f : Space n → ℂ, ContDiff ℝ ∞ f ∧ lowSum ht N v =ᵐ[volume] f := by
  obtain ⟨g,hg⟩ := lowSum_top ht N v
  obtain ⟨ha,he,_⟩ := youngIndex_spec (le_refl (⊤ : ℝ≥0∞))
  obtain ⟨w,hw,hw',_⟩ := kernel_young ha he (radialApprox (N+1)) g
  rw [← hg, lowSum_reproduce] at hw
  exact ⟨_, smooth_convolution_top _ g, (ae_eq_of_distrib_eq hw).trans hw'⟩

theorem lowSum_congr (ht : r ≠ ⊤) (ht' : q ≠ ⊤) (N : ℕ)
    {v : SpatialLp n r} {u : SpatialLp n q}
    (h : (v : 𝓢'(Space n, ℂ)) = (u : 𝓢'(Space n, ℂ))) :
    lowSum ht N v =ᵐ[volume] lowSum ht' N u := by
  apply ae_eq_of_distrib_eq
  rw [lowSum_distrib, lowSum_distrib, h]

end Strauss.Ten
