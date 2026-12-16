module

public import Strauss.Ten.Kernel

/-! Uniqueness of a tempered distribution from its radial blocks, and reconstruction in Lʳ. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter Topology Finset
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

/-- Transfer equality of all radial blocks to the standard resolution, then take its limit. -/
theorem eq_of_distribBlock_eq {u v : 𝓢'(Space n, ℂ)}
    (h : ∀ j, distribBlock j u = distribBlock j v) : u = v := by
  let K := Rd.LPKernel.standardKernel (Space n)
  let K' := radialKernel (n := n)
  obtain ⟨c, hb, hb'⟩ := K.exists_window K'
  have h' (j : ℕ) : Rd.distribBlock j u = Rd.distribBlock j v := by
    rw [← Rd.LPKernel.standardKernel_kernelDistribBlock]
    rw [K.kernelDistribBlock_eq_sum K' hb hb' u j, K.kernelDistribBlock_eq_sum K' hb hb' v j]
    exact sum_congr rfl fun k _ ↦ congrArg
      (TemperedDistribution.fourierMultiplierCLM ℂ (𝓕 (K.kernelLpBlockS j) : 𝓢(Space n, ℂ))) (h k)
  have hu := Rd.tendsto_sum_distribBlock u
  simp_rw [h'] at hu
  exact tendsto_nhds_unique hu (Rd.tendsto_sum_distribBlock v)

theorem distribBlock_separated {j k : ℕ} (h : j + 2 ≤ k ∨ k + 2 ≤ j)
    (u : 𝓢'(Space n, ℂ)) : distribBlock k (distribBlock j u) = 0 := by
  have he : (pieceSymbol j : Space n → ℂ) * (pieceSymbol k : Space n → ℂ) =
      fun _ ↦ (0 : ℂ) := by
    ext η
    simp only [Pi.mul_apply, pieceSymbol_apply, ← Complex.ofReal_mul, piece_separated h,
      Complex.ofReal_zero]
  rw [distribBlock_eq, distribBlock_eq,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (pieceSymbol j).hasTemperateGrowth (pieceSymbol k).hasTemperateGrowth, he,
    TemperedDistribution.fourierMultiplierCLM_const]
  simp

/-- Every fixed block stabilizes after its two possible neighbours have entered the sum. -/
theorem distribBlock_partial_sum (j N : ℕ) (hN : j + 2 ≤ N) (u : 𝓢'(Space n, ℂ)) :
    distribBlock j (∑ k ∈ range N, distribBlock k u) = distribBlock j u := by
  let K := radialKernel (n := n)
  have hb : K.b ≤ 2 ^ 1 * K.a := by
    change 2 / (2 * Real.pi) ≤ (2 : ℝ) ^ 1 * (1 / (2 * Real.pi))
    rw [pow_one, ← mul_div_assoc, mul_one]
  have hw : distribBlock j u =
      ∑ k ∈ Icc (j - 1) (j + 1), distribBlock j (distribBlock k u) :=
    K.kernelDistribBlock_eq_sum K hb hb u j
  rw [map_sum]
  refine Eq.trans (Finset.sum_subset ?_ ?_).symm hw.symm
  · intro k hk
    rw [mem_range]
    rw [mem_Icc] at hk
    omega
  · intro k _ hk
    rw [mem_Icc] at hk
    exact distribBlock_separated (by omega) u

theorem eq_of_tendsto_distribBlock {u v : 𝓢'(Space n, ℂ)}
    (h : Tendsto (fun N ↦ ∑ j ∈ range N, distribBlock j u) atTop (𝓝 v)) :
    u = v := by
  refine eq_of_distribBlock_eq fun j ↦ ?_
  have hj := ((distribBlock (n := n) j).continuous.tendsto v).comp h
  apply tendsto_nhds_unique (tendsto_const_nhds (x := distribBlock j u)) (hj.congr' ?_)
  filter_upwards [eventually_ge_atTop (j + 2)] with N hN
  exact distribBlock_partial_sum j N hN u

theorem eq_of_tendsto_Lp_blocks {r : ℝ≥0∞} [Fact (1 ≤ r)] {u : 𝓢'(Space n, ℂ)}
    {g : ℕ → Lp ℂ r (volume : Measure (Space n))} {f : Lp ℂ r (volume : Measure (Space n))}
    (hg : ∀ j, distribBlock j u = (g j : 𝓢'(Space n, ℂ)))
    (hf : Tendsto (fun N ↦ ∑ j ∈ range N, g j) atTop (𝓝 f)) :
    u = (f : 𝓢'(Space n, ℂ)) := by
  refine eq_of_tendsto_distribBlock ?_
  refine (((Lp.toTemperedDistributionCLM ℂ volume r).continuous.tendsto f).comp hf).congr
    fun N ↦ ?_
  simp only [Function.comp_apply, map_sum, Lp.toTemperedDistributionCLM_apply, hg]

end Strauss.Ten
