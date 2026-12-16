module

public import Strauss.Ten.CompactSource

/-! Realizing the algebraic tensor span as smooth physical spacetime sources. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {σ t T : ℝ}
variable {Φ Ψ : ℝ → 𝓢(Space n, ℂ)}

def sourceCurve (Φ : ℝ → 𝓢(Space n, ℂ)) (t : ℝ) : L2 n :=
  (Φ t).toLp 2 volume

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem compactTensor_realize (hσ : 0 ≤ σ) {g : Lp (L2 n) 1 μ}
    (hg : g ∈ Submodule.span ℝ (compactTensorValues μ n σ)) :
    ∃ Φ : ℝ → 𝓢(Space n, ℂ), CompactSource Φ ∧
      ∀ᵐ t ∂μ, sourceCurve Φ t = hsDown hσ (g t) := by
  let D : L2 n →L[ℝ] L2 n := (hsDown hσ).restrictScalars ℝ
  let L : 𝓢(Space n, ℂ) →L[ℝ] L2 n := SchwartzMap.toLpCLM ℝ ℂ 2 volume
  change ∃ Φ : ℝ → 𝓢(Space n, ℂ), CompactSource Φ ∧ ∀ᵐ t ∂μ, L (Φ t) = D (g t)
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨_,⟨φ,hφ,rfl⟩,_,⟨w,hw,rfl⟩,rfl⟩ := hg
    refine ⟨_,compactSource_tensor w φ hw hφ,?_⟩
    let c := hsValue σ (φ.toLp 2 volume)
    have hc : D c = L φ := hsDown_hsValue hσ (memHs_schwartz hσ φ)
    filter_upwards [((ContinuousLinearMap.lsmul ℝ ℝ).flip c).coeFn_compLp (w.toLp 1 μ),
      w.coeFn_toLp 1 μ] with t ht hw'
    change L (w t • φ) = D ((((ContinuousLinearMap.lsmul ℝ ℝ).flip c).compLp (w.toLp 1 μ)) t)
    rw [ht,hw',ContinuousLinearMap.flip_apply,ContinuousLinearMap.lsmul_apply,
      map_smul,map_smul,hc]
  | zero =>
    refine ⟨_,compactSource_zero n,?_⟩
    filter_upwards [Lp.coeFn_zero (L2 n) 1 μ] with t ht
    rw [ht,Pi.zero_apply,Pi.zero_apply,map_zero,map_zero]
  | add f g _ _ hf hg =>
    obtain ⟨Φ,hΦ,he⟩ := hf
    obtain ⟨Ψ,hΨ,he'⟩ := hg
    refine ⟨_,hΦ.add hΨ,?_⟩
    filter_upwards [he,he',Lp.coeFn_add f g] with t ht ht' ha
    rw [ha,Pi.add_apply,Pi.add_apply,map_add,map_add,ht,ht']
  | smul a f _ hf =>
    obtain ⟨Φ,hΦ,he⟩ := hf
    refine ⟨_,hΦ.smul a,?_⟩
    filter_upwards [he,Lp.coeFn_smul a f] with t ht ha
    rw [ha,Pi.smul_apply,Pi.smul_apply,map_smul,map_smul,ht]

theorem compactTensor_weighted (hσ : 0 ≤ σ) {g : Lp (L2 n) 1 μ}
    (hg : g ∈ Submodule.span ℝ (compactTensorValues μ n σ)) :
    ∃ Φ : ℝ → 𝓢(Space n, ℂ), CompactSource Φ ∧
      (fun t ↦ hsValue σ (sourceCurve Φ t)) =ᵐ[μ] ⇑g := by
  obtain ⟨Φ,hΦ,he⟩ := compactTensor_realize hσ hg
  refine ⟨Φ,hΦ,?_⟩
  filter_upwards [he] with t ht
  rw [ht,hsValue_hsDown]

end Strauss.Ten
