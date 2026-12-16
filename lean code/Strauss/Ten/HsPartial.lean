module

public import Strauss.Ten.TimeHs
public import Strauss.Ten.SmoothSum

/-! Finite inhomogeneous sums in Hˢ for the measurability assertion following (tenforce). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal


namespace Strauss.Ten
open Strauss.Free



variable {n : ℕ} {σ : ℝ} {f : L2 n}

theorem weighted_piece_mem_top (σ : ℝ) (j : ℕ) :
    MemLp (fun η : Space n ↦ (weight σ η : ℂ) * (piece j η : ℂ)) ⊤ volume := by
  refine Continuous.memLp_of_hasCompactSupport
    ((Complex.continuous_ofReal.comp (continuous_weight σ)).mul
      (Complex.continuous_ofReal.comp (contDiff_piece j).continuous)) ?_
  exact ((compact_piece j).comp_left Complex.ofReal_zero).mul_left
    (f := fun η ↦ (weight σ η : ℂ))

def weightedBlock (σ : ℝ) (j : ℕ) : L2 n →L[ℂ] L2 n :=
  fourierCLM ℂ (L2 n) ∘L Lp.fourierMultiplierCLM ℂ (MemLp.toLp _ (weighted_piece_mem_top σ j))

theorem weightedBlock_ae (σ : ℝ) (j : ℕ) (f : L2 n) :
    ⇑(weightedBlock σ j f) =ᵐ[volume] fun η ↦ (weight σ η : ℂ) * (𝓕 (blockTwo j f) : L2 n) η := by
  rw [weightedBlock,ContinuousLinearMap.comp_apply,fourierCLM_apply]
  filter_upwards [Lp.coeFn_fourier_fourierMultiplierCLM_toLp f (weighted_piece_mem_top σ j),
    fourier_blockTwo j f] with η hw he
  rw [hw,he,smul_eq_mul,mul_assoc]

def partialTwo (N : ℕ) (f : L2 n) : L2 n := ∑ j ∈ Finset.range (N+1), blockTwo j f

theorem partialTwo_scaled (σ : ℝ) (N : ℕ) (f : L2 n) :
    ⇑(∑ j ∈ Finset.range (N+1), weightedBlock σ j f : L2 n) =ᵐ[volume]
      fun η ↦ (weight σ η : ℂ) * (𝓕 (partialTwo N f) : L2 n) η := by
  have hm : ∀ᵐ η ∂volume, ∀ j, weightedBlock σ j f η =
      (weight σ η : ℂ) * (𝓕 (blockTwo j f) : L2 n) η :=
    ae_all_iff.mpr fun j ↦ weightedBlock_ae σ j f
  simp only [partialTwo,fourier_sum]
  filter_upwards [hm,Lp.coeFn_finsetSum (Finset.range (N+1)) (fun j ↦ weightedBlock σ j f),
    Lp.coeFn_finsetSum (Finset.range (N+1)) (fun j ↦ (𝓕 (blockTwo j f) : L2 n))] with η he h₁ h₂
  rw [h₁,h₂,Finset.sum_apply,Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ he j

theorem memHs_partialTwo (σ : ℝ) (N : ℕ) (f : L2 n) : MemHs σ (partialTwo N f) :=
  (Lp.memLp _).ae_eq (partialTwo_scaled σ N f)

theorem hsValue_partialTwo (σ : ℝ) (N : ℕ) (f : L2 n) :
    hsValue σ (partialTwo N f) = ∑ j ∈ Finset.range (N+1), weightedBlock σ j f :=
  Lp.ext ((hsValue_ae (memHs_partialTwo σ N f)).trans (partialTwo_scaled σ N f).symm)

theorem continuous_hsValue_partialTwo (σ : ℝ) (N : ℕ) :
    Continuous (fun f : L2 n ↦ hsValue σ (partialTwo N f)) := by
  simp_rw [hsValue_partialTwo]
  exact continuous_finsetSum _ fun j _ ↦ (weightedBlock σ j).continuous

end Strauss.Ten
