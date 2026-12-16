module

public import Strauss.Ten.TensorSource

/-! Approximation by smooth compact spacetime sources in L¹ of the original Sobolev norm. -/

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

variable {μ : Measure ℝ} {F G : ℝ → L2 n}

theorem hsValue_sub {f g : L2 n} (hf : MemHs σ f) (hg : MemHs σ g) :
    hsValue σ (f - g) = hsValue σ f - hsValue σ g := by
  rw [hsValue_eq (memHs_sub hf hg),hsValue_eq hf,hsValue_eq hg,hsLift_sub]

theorem IntegrableHs.sub (hF : IntegrableHs σ F μ) (hG : IntegrableHs σ G μ) :
    IntegrableHs σ (F-G) μ := by
  refine ⟨?_,(hF.2.sub hG.2).congr ?_⟩
  · filter_upwards [hF.1,hG.1] with t hf hg
    exact memHs_sub hf hg
  · filter_upwards [hF.1,hG.1] with t hf hg
    exact (hsValue_sub hf hg).symm

theorem sourceCurve_integrableHs (hσ : 0 ≤ σ) {v : Lp (L2 n) 1 μ}
    (he : (fun t ↦ hsValue σ (sourceCurve Φ t)) =ᵐ[μ] ⇑v) :
    IntegrableHs σ (sourceCurve Φ) μ :=
  ⟨.of_forall fun t ↦ memHs_schwartz hσ (Φ t),
    (memLp_one_iff_integrable.mp (Lp.memLp v)).congr he.symm⟩

theorem timeHs_sub_eq (hF : IntegrableHs σ F μ) (hG : IntegrableHs σ G μ)
    {u v : Lp (L2 n) 1 μ}
    (he : (fun t ↦ hsValue σ (F t)) =ᵐ[μ] ⇑u)
    (he' : (fun t ↦ hsValue σ (G t)) =ᵐ[μ] ⇑v) :
    (timeHs σ (F-G) μ).toReal = ‖u-v‖ := by
  have hs := hF.sub hG
  rw [timeHs_eq hs.1 hs.2.aestronglyMeasurable,Lp.norm_def]
  congr 1
  refine eLpNorm_congr_ae ?_
  filter_upwards [hF.1,hG.1,he,he',Lp.coeFn_sub u v] with t hf hg ha hb h
  rw [Pi.sub_apply,hsValue_sub hf hg,ha,hb,h,Pi.sub_apply]

theorem compact_source_dense [IsFiniteMeasure μ] (hσ : 0 ≤ σ) (hF : IntegrableHs σ F μ) :
    ∃ Φ : ℕ → ℝ → 𝓢(Space n, ℂ), (∀ j, CompactSource (Φ j)) ∧
      (∀ j, IntegrableHs σ (sourceCurve (Φ j)) μ) ∧
      Tendsto (fun j ↦ (timeHs σ (sourceCurve (Φ j) - F) μ).toReal) atTop (𝓝 0) := by
  have hu := memLp_one_iff_integrable.mpr hF.2
  let u := hu.toLp _
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (dense_compactTensorValues μ n hσ u)
  choose Φ hc he using fun j ↦ compactTensor_weighted hσ (g := v j) (hv j)
  have hΦ := fun j ↦ sourceCurve_integrableHs hσ (he j)
  refine ⟨Φ,hc,hΦ,?_⟩
  simp_rw [fun j ↦ timeHs_sub_eq (hΦ j) hF (he j) hu.coeFn_toLp.symm]
  exact tendsto_iff_norm_sub_tendsto_zero.mp ht

end Strauss.Ten
