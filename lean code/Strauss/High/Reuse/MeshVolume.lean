/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.TauCeti.
Authors: The Tau Ceti contributors

The first proof adapts volume_boxDomain from TauCetiProject/TauCeti,
ad6103861cb942a2d428fa5809705027a3c65a73, TauCeti/Analysis/PDE/Spectrum/Box.lean,
lines 132–140, to the mesh cube and real-valued volume.
-/
module

public import Strauss.High.Boxes
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Volumes used in the upper and lower estimates for a single cylinder. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory

namespace Strauss.High.Grid

variable {n : ℕ} {R l : ℝ}

theorem cube_volume (hR : 0 < R) (z : Fin n → ℤ) :
    volume.real (cube R z) = (2*R)^n := by
  let a (j : Fin n) := 2 * R * (z j : ℝ) - R
  let b (j : Fin n) := 2 * R * (z j : ℝ) + R
  have hle : a ≤ b := by intro j; unfold a b; linarith
  have he : cube R z = (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' (univ.pi fun j => Ioo (a j) (b j)) := by
    ext x
    change (∀ j, |x j - 2 * R * (z j : ℝ)| < R) ↔ ∀ j ∈ univ, x j ∈ Ioo (a j) (b j)
    simp only [mem_univ, forall_const, mem_Ioo, abs_lt, a, b]
    exact forall_congr' fun j => by constructor <;> intro h <;> constructor <;> linarith
  rw [he, measureReal_def, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet,
    Real.volume_pi_Ioo_toReal hle]
  have hdiff (j : Fin n) : b j - a j = 2*R := by unfold a b; ring
  simp [hdiff]

theorem ball_volume (hl : 0 < l) (z : Space n) :
    volume.real (Metric.closedBall z l) =
      l^n * volume.real (Metric.ball (0 : Space n) 1) := by
  rw [Measure.addHaar_real_closedBall volume z hl.le]
  simp only [Space, finrank_euclideanSpace_fin]

theorem unit_ball_volume_pos (n : ℕ) :
    0 < volume.real (Metric.ball (0 : Space n) 1) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne

end Strauss.High.Grid
end
