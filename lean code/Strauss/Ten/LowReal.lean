module

public import Strauss.Ten.AEReal
public import Strauss.Ten.Vendor.TauCompat.Analysis.Bochner.Fourier.Nonneg

/-! Reality of the inverse radial multiplier and a common smooth low-frequency representative. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter ComplexConjugate
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


theorem radialApprox_symm (N : ℕ) (η : Space n) :
    (𝓕 (radialApprox N) : 𝓢(Space n, ℂ)) (-η) =
      conj ((𝓕 (radialApprox N) : 𝓢(Space n, ℂ)) η) := by
  rw [fourier_radialApprox, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fourier_kernelBlock, pieceSymbol_apply, pieceSymbol_apply, piece_even, Complex.conj_ofReal]

theorem radialApprox_real (N : ℕ) : RealValued (⇑(radialApprox (n := n) N)) := by
  intro x
  have h := TauCeti.fourierInv_eq_re_of_map_neg_eq_conj
    (⇑(𝓕 (radialApprox N) : 𝓢(Space n, ℂ))) (radialApprox_symm N) x
  rw [← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq] at h
  exact (congrArg Complex.im h).trans (Complex.ofReal_im _)

variable {r q : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)]

theorem lowSum_real (ht : r ≠ ⊤) (N : ℕ) {v : SpatialLp n r} (hv : AEReal (⇑v)) :
    AEReal (⇑(lowSum ht N v)) := by
  have h := real_convolution (radialApprox_real N) hv
  filter_upwards [lowSum_ae_convolution ht N v] with x hx
  rw [hx, h]

theorem lowSum_common (ht : r ≠ ⊤) (ht' : q ≠ ⊤) (N : ℕ)
    {v : SpatialLp n r} {u : SpatialLp n q} (hv : AEReal (⇑v))
    (h : (v : 𝓢'(Space n, ℂ)) = (u : 𝓢'(Space n, ℂ))) :
    ∃ f : Space n → ℂ, ContDiff ℝ ∞ f ∧ RealValued f ∧
      lowSum ht N v =ᵐ[volume] f ∧ lowSum ht' N u =ᵐ[volume] f := by
  obtain ⟨f,hf,he⟩ := lowSum_smooth ht N v
  exact ⟨f,hf,((lowSum_real ht N hv).congr he).pointwise hf.continuous,
    he,(lowSum_congr ht' ht N h.symm).trans he⟩

end Strauss.Ten
