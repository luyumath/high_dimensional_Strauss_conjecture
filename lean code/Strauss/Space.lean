module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod

/-! Euclidean space and the measures on the half-line and on space-time (Section 1.5). -/

@[expose] public section

open MeasureTheory

namespace Strauss

/-- Euclidean space with its usual inner product. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The time interval in (1.3), including the initial slice. -/
def time : Set ℝ := Set.Ici 0

/-- Time is an ambient real variable, integrated over the half-line. -/
noncomputable def timeMeasure : Measure ℝ := volume.restrict time

/-- Time first, space second, with spatial Lebesgue measure. -/
noncomputable def spaceTimeMeasure (n : ℕ) : Measure (ℝ × Space n) :=
  timeMeasure.prod (volume : Measure (Space n))

end Strauss
