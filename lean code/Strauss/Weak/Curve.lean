module

public import Strauss.Weak.Formulation
public import Strauss.Weak.SpatialTrace
public import Strauss.Weak.TimeTrace
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! The continuous curves and the traces in (1.5), separate from the weak identity. -/

@[expose] public section

open MeasureTheory Set

namespace Strauss
namespace Weak

/-- One spacetime representative, two function classes and n + 1 derivative classes. -/
structure SolutionCurve (n : ℕ) (p q : ℝ) where
  value : ℝ × Space n → ℝ
  inLp : ℝ → Lp ℝ (ENNReal.ofReal p) (volume : Measure (Space n))
  inLq : ℝ → Lp ℝ (ENNReal.ofReal q) (volume : Measure (Space n))
  velocity : ℝ → Lp ℝ (ENNReal.ofReal q) (volume : Measure (Space n))
  gradient : Fin n → ℝ → Lp ℝ (ENNReal.ofReal q) (volume : Measure (Space n))

namespace SolutionCurve

variable {n : ℕ} {p q : ℝ}

/-- The position is a trace in both spaces, and the velocity is a trace in Lᑫ. -/
def HasData (u : SolutionCurve n p q) (ε : ℝ) (f g : SpatialTest n) : Prop :=
  (u.inLp 0 : Space n → ℝ) =ᵐ[volume] (fun x => ε * f x) ∧
  (u.inLq 0 : Space n → ℝ) =ᵐ[volume] (fun x => ε * f x) ∧
  (u.velocity 0 : Space n → ℝ) =ᵐ[volume] (fun x => ε * g x)

/-- Spatial support is tested for each fixed t, including zero. -/
def Supported (u : SolutionCurve n p q) (R₀ : ℝ) : Prop :=
  ∀ t ∈ time, {x : Space n | t + R₀ < ‖x‖}.indicator
    (u.inLp t : Space n → ℝ) =ᵐ[volume] 0

/-- The two requirements on each member of the family when both data vanish. -/
def NonnegativeNonzero (u : SolutionCurve n p q) : Prop :=
  (∀ t ∈ time, ∀ᵐ x ∂volume, 0 ≤ u.inLp t x) ∧ ∃ t ∈ time, u.inLp t ≠ 0

variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]

/-- The closed-graph formulation of the first line of (1.5). -/
structure Regular (u : SolutionCurve n p q) : Prop where
  measurable : Measurable ((time ×ˢ (univ : Set (Space n))).domRestrict u.value)
  repP : RepresentsOn p time u.inLp u.value
  repQ : RepresentsOn q time u.inLq u.value
  continuousP : ContinuousOn u.inLp time
  continuousQ : ContinuousOn u.inLq time
  continuousVelocity : ContinuousOn u.velocity time
  continuousGradient : ∀ i, ContinuousOn (u.gradient i) time
  spatial : ∀ i t, t ∈ time → HasSpatialDerivative i (u.inLq t) (u.gradient i t)
  integral : ∀ t ∈ time, u.inLq t = u.inLq 0 + ∫ s in (0 : ℝ)..t, u.velocity s

variable {u v : SolutionCurve n p q}

theorem Regular.timeDeriv (h : u.Regular) :
    ContDiffOn ℝ 1 u.inLq time ∧ EqOn (derivWithin u.inLq time) u.velocity time :=
  time_contDiffOn h.continuousVelocity h.integral

theorem Regular.initial_velocity {ε : ℝ} {f g : SpatialTest n}
    (h : u.Regular) (hi : u.HasData ε f g) :
    (fun x : Space n => (derivWithin u.inLq time 0) x) =ᵐ[volume] fun x => ε * g x := by
  rw [h.timeDeriv.2 (show (0 : ℝ) ∈ time from le_rfl)]
  exact hi.2.2

theorem Regular.localPower (h : u.Regular) (hp : 1 < p) : LocalPower p u.value :=
  h.repP.localPower hp.le h.measurable h.continuousP

/-- Positive Lᵖ distance at a single positive time rules out spacetime a.e. equality. -/
theorem Regular.not_ae_eq (hu : u.Regular) (hv : v.Regular) (hp : 1 < p)
    (hd : ∃ t : ℝ, 0 < t ∧ 0 < ‖u.inLp t - v.inLp t‖) :
    ¬ u.value =ᵐ[spaceTimeMeasure n] v.value :=
  fun h =>
    let ⟨t, ht, hdist⟩ := hd
    have he := sameCurve n p hp.le u.inLp v.inLp u.value v.value hu.continuousP
      hv.continuousP hu.repP hv.repP h (show t ∈ time from ht.le)
    (norm_pos_iff.mp hdist) (sub_eq_zero.mpr he)

end SolutionCurve
end Weak

end Strauss
end
