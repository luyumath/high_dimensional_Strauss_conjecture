module

public import Strauss.Ten.Fourth

/-! One-dimensional Euclidean coordinates for Lemma 5.A3. Frequencies, volume and directional derivatives. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal LineDeriv

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


section SchwartzEnergy
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

theorem eHsSq_schwartz (s : ℝ) (f : 𝓢(V, ℂ)) :
    eHsSq s (f.toLp 2) = ∫⁻ η, ENNReal.ofReal (weight s η ^ 2) * ‖𝓕 f η‖ₑ ^ 2 := by
  rw [eHsSq, SchwartzMap.toLp_fourier_eq]
  refine lintegral_congr_ae ?_
  filter_upwards [(𝓕 f).coeFn_toLp 2] with η hη
  rw [hη]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem weight_isometry (A : W ≃ₗᵢ[ℝ] V) (s : ℝ) (η : W) : weight s (A η) = weight s η := by
  rw [weight, weight, Rd.besselWeight, Rd.besselWeight, ← A.map_smul, A.norm_map]

theorem eHsSq_isometry (A : W ≃ₗᵢ[ℝ] V) (s : ℝ) (f : 𝓢(V, ℂ)) :
    eHsSq s ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv f).toLp 2) =
      eHsSq s (f.toLp 2) := by
  rw [eHsSq_schwartz, eHsSq_schwartz]
  refine Eq.trans ?_ (A.measurePreserving.lintegral_comp_emb A.toHomeomorph.measurableEmbedding
    (fun η ↦ ENNReal.ofReal (weight s η ^ 2) * ‖𝓕 f η‖ₑ ^ 2))
  refine lintegral_congr fun η ↦ ?_
  simp only [weight_isometry, SchwartzMap.fourier_coe,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  rw [LinearIsometryEquiv.coe_toContinuousLinearEquiv, Real.fourier_comp_linearIsometry A]

end SchwartzEnergy

def lineCoord : Space 1 ≃ₗᵢ[ℝ] ℝ := (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm

def unitDir : Space 1 := lineCoord.symm 1

theorem norm_unitDir : ‖unitDir‖ = 1 := by rw [unitDir, lineCoord.symm.norm_map, norm_one]

def lineLift : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(Space 1, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ lineCoord.toContinuousLinearEquiv

theorem lineLift_apply (f : 𝓢(ℝ, ℂ)) (x : Space 1) : lineLift f x = f (lineCoord x) := rfl

theorem lineLift_eHsSq (s : ℝ) (f : 𝓢(ℝ, ℂ)) :
    eHsSq s ((lineLift f).toLp 2) = eHsSq s (f.toLp 2) := eHsSq_isometry lineCoord s f

theorem lineDeriv_lineLift (f : 𝓢(ℝ, ℂ)) :
    ∂_{unitDir} (lineLift f) = lineLift (∂_{(1 : ℝ)} f) := by
  unfold lineLift
  rw [SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv,
    show lineCoord.toContinuousLinearEquiv unitDir = 1 from lineCoord.apply_symm_apply 1]

theorem lineLift_iterated (j : ℕ) (f : 𝓢(ℝ, ℂ)) :
    ∂^{fun _ : Fin j ↦ unitDir} (lineLift f) =
      lineLift (∂^{fun _ : Fin j ↦ (1 : ℝ)} f) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left
      (fun _ : Fin (j + 1) ↦ (1 : ℝ))]
    change ∂_{unitDir} (∂^{fun _ : Fin j ↦ unitDir} (lineLift f)) = _
    rw [ih, lineDeriv_lineLift]
    rfl

theorem iterated_line_apply (j : ℕ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (∂^{fun _ : Fin j ↦ (1 : ℝ)} f) x = iteratedDeriv j (⇑f) x := by
  induction j generalizing x with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ j ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left, SchwartzMap.lineDerivOp_apply_eq_fderiv,
      iteratedDeriv_succ, deriv]
    have he : ⇑(∂^{fun _ : Fin j ↦ (1 : ℝ)} f) = iteratedDeriv j (⇑f) := funext ih
    exact congrArg (fun g : ℝ → ℂ ↦ fderiv ℝ g x 1) he

theorem lineLift_iterated_apply (j : ℕ) (f : 𝓢(ℝ, ℂ)) (x : Space 1) :
    (∂^{fun _ : Fin j ↦ unitDir} (lineLift f)) x = iteratedDeriv j (⇑f) (lineCoord x) := by
  rw [lineLift_iterated, lineLift_apply, iterated_line_apply]

end Strauss.Ten
