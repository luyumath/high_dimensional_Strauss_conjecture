module

public import Strauss.Ten.SolutionSpaces

/-! The local comparison class is exactly the Bochner class with the equation in (5.17). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set Metric
open scoped ContDiff

namespace Strauss.Ten
open Strauss.Free

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)

theorem localIntegralPath_iff (h k : L2 10) (v : TenPath p h₂ h₃) :
    LocalIntegralPath p h₂ h₃ h k v ↔
      (∃ W : ℝ → StrongBesov 10 (ten_s_pos p h₂ h₃) (eRho0_ne_top p h₂ h₃),
        (∀ T > 0, MemLp W (ENNReal.ofReal p) (closedTime 0 T)) ∧
        strongDown (ten_s_pos p h₂ h₃) (eRho0_ne_top p h₂ h₃) 10 ∘ W =ᵐ[timeMeasure] v) ∧
      realPath v timeMeasure ∧
      ∀ᵐ t ∂timeMeasure, ⇑(v t) =ᵐ[volume]
        ⇑(wave t h k + duhamel (pathForce p h₂ h₃ v) t) := by
  have hs := ten_s_pos p h₂ h₃
  have hr := eRho0_ne_top p h₂ h₃
  have hp := (timeExponent_pos p h₂).ne'
  constructor
  · intro hv
    have hW (T : ℝ) (hT : 0 < T) := timeBesov_strong hs hr hp (hv T hT).1
    refine ⟨⟨strongValue hs hr ∘ v,fun T hT ↦ (hW T hT).1,?_⟩,?_,?_⟩
    · apply ae_forward_of_finite
      exact fun T hT ↦ (hW T hT).2.1
    · apply ae_forward_of_finite
      exact fun T hT ↦ (hv T hT).2.1
    apply ae_forward_of_finite
    intro T hT
    filter_upwards [(hv T hT).2.2] with t ht
    rw [← integral_equation p h₂ h₃ h k v t]
    exact ht
  rintro ⟨⟨W,hW,he⟩,ha,hb⟩ T hT
  have hm := closedTime_forward (b := T) le_rfl
  refine ⟨memTimeBesov_of_strong hs hr (hW T hT) (ae_mono hm he),ae_mono hm ha,?_⟩
  filter_upwards [ae_mono hm hb] with t ht
  rw [integral_equation]
  exact ht

end Strauss.Ten
