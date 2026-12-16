module

public import Strauss.Ten.TraceLimit

/-! Passing the two integrations by parts to L¹ Sobolev forcing, including terminal traces. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open TauCeti Set

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {t a b T σ : ℝ} {J : Set ℝ}
variable {U V A F P Q R B : ℝ → L2 n}

theorem duhamel_green (hσ : 0 ≤ σ) (hT : 0 ≤ T)
    (hF : IntegrableHs σ F (closedTime 0 T))
    (hp : IsWaveSolutionOn P Q R B (Icc 0 T)) (hb : ContinuousOn B (Icc 0 T)) :
    (∫ t, inner ℂ (B t) (duhamel F t) - inner ℂ (P t) (F t) ∂closedTime 0 T) =
      inner ℂ (Q T) (duhamel F T) - inner ℂ (P T) (duhamelVelocity F T) := by
  let _ := closedTime_finite 0 T
  obtain ⟨Φ,hΦ,hS,hL⟩ := compact_source_dense hσ hF
  have hP : ContinuousOn P (Icc 0 T) :=
    fun t ht ↦ (hp.hasDerivWithinAt t ht).continuousWithinAt
  have hf := integrable_of_integrableHs hσ hF
  have hs := fun j ↦ integrable_of_integrableHs hσ (hS j)
  have hu := duhamel_time_integrable hT hf
  have hv := fun j ↦ duhamel_time_integrable hT (hs j)
  have hleft := time_inner_tendsto hb hv hu (duhamel_l1_limit hσ hT hF hS hL)
  have hright := time_inner_tendsto hP hs hf (source_l1_limit hσ hF hS hL)
  obtain ⟨hD,hV⟩ := trace_limit hσ hF hS hL (show T ∈ Icc 0 T from ⟨hT,le_rfl⟩)
  have hterm := ((tendsto_const_nhds (x := Q T)).inner (𝕜 := ℂ) hD).sub
    ((tendsto_const_nhds (x := P T)).inner (𝕜 := ℂ) hV)
  rw [integral_sub (time_inner_integrable hb hu) (time_inner_integrable hP hf)]
  refine tendsto_nhds_unique (hleft.sub hright) (hterm.congr' ?_)
  filter_upwards with j
  rw [← integral_sub (time_inner_integrable hb (hv j)) (time_inner_integrable hP (hs j))]
  exact ((hΦ j).duhamel_green hT hp hb).symm

theorem duhamel_green_zero (hσ : 0 ≤ σ) (hT : 0 ≤ T)
    (hF : IntegrableHs σ F (closedTime 0 T))
    (hp : IsWaveSolutionOn P Q R B (Icc 0 T)) (hb : ContinuousOn B (Icc 0 T))
    (hz : P T = 0) (hz' : Q T = 0) :
    (∫ t, inner ℂ (B t) (duhamel F t) - inner ℂ (P t) (F t) ∂closedTime 0 T) = 0 := by
  rw [duhamel_green hσ hT hF hp hb,hz,hz',inner_zero_left,inner_zero_left,sub_zero]

end Strauss.Ten
