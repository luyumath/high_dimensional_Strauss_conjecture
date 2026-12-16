module

public import Strauss.Ten.CurveTail
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! The joint limit is zero off the measurable convergence set (§1.5). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free

variable {α : Type*} {F : ℕ → α → ℝ} {k : ℕ} {z : α}

def curveLimit (F : ℕ → α → ℝ) : α → ℝ :=
  {z | ∃ a, Tendsto (fun i ↦ F i z) atTop (𝓝 a)}.indicator
    (fun z ↦ limUnder atTop (fun i ↦ F i z))

theorem curveLimit_meas [MeasurableSpace α] (hF : ∀ j, StronglyMeasurable (F j)) :
    StronglyMeasurable (curveLimit F) :=
  (StronglyMeasurable.limUnder hF).indicator (StronglyMeasurable.measurableSet_exists_tendsto hF)

theorem curveLimit_tail
    (hs : Summable (fun j : ℕ ↦ ‖F (k+j+1) z - F (k+j) z‖)) :
    ‖curveLimit F z - F k z‖ₑ ≤ ∑' j : ℕ, ‖F (k+j+1) z - F (k+j) z‖ₑ := by
  have hc : CauchySeq (fun j ↦ F (j+k) z) := by
    apply cauchySeq_of_summable_dist
    refine hs.congr fun j ↦ ?_
    dsimp
    rw [dist_comm,dist_eq_norm,show j.succ+k = k+j+1 by omega,Nat.add_comm j k,Real.norm_eq_abs]
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hc
  have h : Tendsto (fun i ↦ F i z) atTop (𝓝 a) := (tendsto_add_atTop_iff_nat k).mp ha
  have hl : curveLimit F z = a := by
    rw [curveLimit,indicator_of_mem (show z ∈ {y | ∃ c, Tendsto (fun i ↦ F i y) atTop (𝓝 c)}
      from ⟨a,h⟩)]
    exact h.limUnder_eq
  rw [hl,← eDist_eq_eNorm_sub,edist_comm]
  exact edist_le_tsum_of_edist_le_of_tendsto (fun j ↦ ‖F (j+1) z - F j z‖ₑ)
    (fun j ↦ by rw [edist_comm,eDist_eq_eNorm_sub]) h k

end Strauss.Ten
