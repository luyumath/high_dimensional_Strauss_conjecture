module

public import Strauss.Ten.HsPartial

/-! Convergence of the exact finite sums in Hˢ and strong time measurability in §5.2. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal


namespace Strauss.Ten
open Strauss.Free



variable {n : ℕ} {σ : ℝ} {f : L2 n}

theorem partialTwo_tendsto (f : L2 n) : Tendsto (fun N ↦ partialTwo N f) atTop (𝓝 f) := by
  unfold partialTwo
  simp_rw [blockTwo_eq,blockTwoCLM]
  refine Lp.tendsto_sum_fourierMultiplierCLM_of_tendsto
    (m := fun j ↦ (piece_mem_top j).toLp _) (ψ := fun j η ↦ (piece j η : ℂ))
    (fun j ↦ (piece_mem_top j).coeFn_toLp) (fun N ↦ Finset.range (N+1)) (C := 1) ?_ ?_ f
  · intro N η
    rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
    exact sum_piece_abs_le N η
  · refine .of_forall fun η ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_sum_piece_one η] with N hN
    rw [← Complex.ofReal_sum,hN,Complex.ofReal_one]

theorem weightedBlock_eq (hf : MemHs σ f) (j : ℕ) :
    weightedBlock σ j f = 𝓕 (blockTwo j (𝓕⁻ (hsValue σ f) : L2 n)) := by
  apply Lp.ext
  filter_upwards [weightedBlock_ae σ j f,fourier_blockTwo j f,hsValue_ae hf,
    fourier_blockTwo j (𝓕⁻ (hsValue σ f) : L2 n)] with η hw hp hs he
  rw [hw,hp,he,fourier_fourierInv_eq,hs,mul_left_comm]

theorem hsValue_partialTwo_tendsto (hf : MemHs σ f) :
    Tendsto (fun N ↦ hsValue σ (partialTwo N f)) atTop (𝓝 (hsValue σ f)) := by
  have h := (fourierCLM ℂ (L2 n)).continuous.continuousAt.tendsto.comp
    (partialTwo_tendsto (𝓕⁻ (hsValue σ f) : L2 n))
  simp_rw [hsValue_partialTwo,weightedBlock_eq hf]
  simpa only [Function.comp_def, fourierCLM_apply,partialTwo, fourier_sum,
    fourier_fourierInv_eq] using h

variable {F : ℝ → L2 n} {μ : Measure ℝ}

theorem hs_partial_meas (hF : AEStronglyMeasurable F μ) (σ : ℝ) (N : ℕ) :
    AEStronglyMeasurable (fun t ↦ hsValue σ (partialTwo N (F t))) μ :=
  (continuous_hsValue_partialTwo σ N).comp_aestronglyMeasurable hF

theorem hsValue_meas (hF : AEStronglyMeasurable F μ) (ha : ∀ᵐ t ∂μ, MemHs σ (F t)) :
    AEStronglyMeasurable (fun t ↦ hsValue σ (F t)) μ :=
  aestronglyMeasurable_of_tendsto_ae atTop (hs_partial_meas hF σ)
    (ha.mono fun _ ht ↦ hsValue_partialTwo_tendsto ht)

theorem integrableHs_iff (hσ : 0 ≤ σ) :
    IntegrableHs σ F μ ↔ AEStronglyMeasurable F μ ∧ timeHs σ F μ ≠ ⊤ := by
  refine ⟨fun hF ↦ ⟨(integrable_of_integrableHs hσ hF).aestronglyMeasurable,timeHs_ne_top hF⟩,
    fun h ↦ integrableHs_of_timeHs h.2 ?_⟩
  exact hsValue_meas h.1 (ae_memHs_of_timeHs h.2)

end Strauss.Ten
