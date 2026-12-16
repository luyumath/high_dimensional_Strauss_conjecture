module

public import Strauss.Ten.FreqTail

/-! Bernstein on the finite frequency sum, and reproduction by the next cutoff. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open LineDeriv Finset
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {r q : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)] {k : ℕ}

/-- Every directional derivative has an Lᵠ representative, including q = r and q = ∞. -/
theorem lowSum_derivatives (ht : r ≠ ⊤) (hrq : r ≤ q) (N : ℕ) (v : SpatialLp n r)
    (m : Fin k → Space n) :
    ∃ g : SpatialLp n q, ∂^{m} (lowSum ht N v : 𝓢'(Space n, ℂ)) =
      (g : 𝓢'(Space n, ℂ)) := by
  obtain ⟨_,_,h⟩ := bernstein_block hrq m
  choose g hg _ using fun j ↦ h j _ _ (distribBlock_lp ht j v)
  refine ⟨∑ j ∈ range (N+1), g j,?_⟩
  rw [lowSum_distrib, iteratedLineDerivOp_sum, Lp.toTemperedDistribution_sum]
  exact sum_congr rfl fun j _ ↦ hg j

theorem lowSum_top (ht : r ≠ ⊤) (N : ℕ) (v : SpatialLp n r) :
    ∃ g : SpatialLp n ⊤, (lowSum ht N v : 𝓢'(Space n, ℂ)) = (g : 𝓢'(Space n, ℂ)) := by
  simpa only [iteratedLineDerivOp_fin_zero] using
    lowSum_derivatives ht le_top N v (Fin.elim0 : Fin 0 → Space n)

theorem distribBlock_comm (j k : ℕ) (u : 𝓢'(Space n, ℂ)) :
    distribBlock j (distribBlock k u) = distribBlock k (distribBlock j u) := by
  rw [distribBlock_eq, distribBlock_eq,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (pieceSymbol k).hasTemperateGrowth (pieceSymbol j).hasTemperateGrowth,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (pieceSymbol j).hasTemperateGrowth (pieceSymbol k).hasTemperateGrowth, mul_comm]

theorem lowSum_reproduce (ht : r ≠ ⊤) (N : ℕ) (v : SpatialLp n r) :
    TemperedDistribution.fourierMultiplierCLM ℂ (𝓕 (radialApprox (N+1)) : 𝓢(Space n, ℂ))
      (lowSum ht N v : 𝓢'(Space n, ℂ)) = (lowSum ht N v : 𝓢'(Space n, ℂ)) := by
  rw [← sum_distribBlock_radial, lowSum_distrib]
  simp_rw [map_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' := mem_range.mp hj
  refine (sum_congr rfl fun k _ ↦ distribBlock_comm k j (v : 𝓢'(Space n, ℂ))).trans ?_
  rw [← map_sum, distribBlock_partial_sum j _ (by omega)]

end Strauss.Ten
