module

public import Strauss.Ten.WaveForce
public import Strauss.Ten.WaveData

/-! Both linear estimates of §5.2 with one constant chosen before the data and the source. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal


namespace Strauss.Ten
open Strauss.Free



variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)

theorem ten_s_pos : 0 < s p h₂ h₃ := lt_of_lt_of_le (by norm_num) (s_bounds p h₂ h₃).1

theorem tenLinear :
    ∃ C₀ : ℝ, 0 < C₀ ∧
    (∀ (h k : L2 10) (F : ℝ → L2 10), MemHs (s p h₂ h₃ + 1) h → MemHs (s p h₂ h₃) k →
      IntegrableHs (s p h₂ h₃) F forwardTime →
      waveBesov (fun t ↦ wave t h k) (s p h₂ h₃) (ENNReal.ofReal p) (eRho0 p h₂ h₃) forwardTime +
        waveBesov (duhamel F) (s p h₂ h₃) (ENNReal.ofReal p) (eRho0 p h₂ h₃) forwardTime ≤
        ENNReal.ofReal C₀ * (eHsNorm (s p h₂ h₃ + 1) h + eHsNorm (s p h₂ h₃) k +
          timeHs (s p h₂ h₃) F forwardTime) ∧
      ENNReal.ofReal C₀ * (eHsNorm (s p h₂ h₃ + 1) h + eHsNorm (s p h₂ h₃) k +
          timeHs (s p h₂ h₃) F forwardTime) ≠ ⊤) ∧
    (∀ F : ℝ → L2 10, Integrable F forwardTime →
      waveMixed (duhamel F) (ENNReal.ofReal p) (eRho0 p h₂ h₃) forwardTime ≤
        ENNReal.ofReal C₀ * eLpNorm F 1 forwardTime) := by
  obtain ⟨A,hA,ha⟩ := free_besov p h₂ h₃ (s p h₂ h₃)
  obtain ⟨B,_,hb⟩ := duhamel_besov p h₂ h₃ (ten_s_pos p h₂ h₃).le
  let C := max A (max B (freeCost p h₂ h₃))
  have h₁ : A ≤ C := le_max_left _ _
  have h₂' : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₃' : freeCost p h₂ h₃ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,hA.trans_le h₁,fun h k F hh hk hF ↦ ⟨?_,?_⟩,fun F hF ↦ ?_⟩
  · rw [mul_add]
    exact add_le_add
      ((ha h k).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal h₁) _))
      ((hb F hF).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal h₂') _))
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨((eHsNorm_lt_top_iff _ _).mpr hh).ne,
        ((eHsNorm_lt_top_iff _ _).mpr hk).ne⟩, timeHs_ne_top hF⟩)
  · exact (duhamel_low p h₂ h₃ hF).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal h₃') _)

end Strauss.Ten
