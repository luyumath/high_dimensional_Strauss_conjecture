module

public import Strauss.Space
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Integral.Prod

/-! Test functions and the weak identity (1.3) on the closed time half-line. -/

@[expose] public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Distributions ContDiff

namespace Strauss

/-- Real smooth compactly supported functions, for the data and spatial tests. -/
abbrev SpatialTest (n : ℕ) := 𝓓((⊤ : Opens (Space n)), ℝ)

/-- The test is defined on all of spacetime, so its value and derivative at zero are free. -/
abbrev SpacetimeTest (n : ℕ) := 𝓓((⊤ : Opens (ℝ × Space n)), ℝ)

variable {n : ℕ}

/-- Support of the two prescribed data, before scaling by ε. -/
def DataInBall (f g : SpatialTest n) (R₀ : ℝ) : Prop :=
  tsupport f ∪ tsupport g ⊆ Metric.ball 0 R₀

namespace Weak

/-- Time derivative of a test function. -/
def dt (ψ : SpacetimeTest n) : SpacetimeTest n :=
  TestFunction.lineDerivCLM ℝ (1, 0) ψ

/-- Spatial derivative of a spacetime test. -/
def dx (i : Fin n) (ψ : SpacetimeTest n) : SpacetimeTest n :=
  TestFunction.lineDerivCLM ℝ (0, EuclideanSpace.single i 1) ψ

/-- The sign convention in (1.1): second time derivative minus spatial Laplacian. -/
def wave (ψ : SpacetimeTest n) : SpacetimeTest n :=
  dt (dt ψ) - ∑ i : Fin n, dx i (dx i ψ)

/-- Derivative of a spatial test in the weak Sobolev identity. -/
def spatialDeriv (i : Fin n) (φ : SpatialTest n) : SpatialTest n :=
  TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ

/-- The coefficient is constrained only on the time half-line. -/
def IsWeight (W : ℝ × Space n → ℝ) : Prop :=
  ContinuousOn W (time ×ˢ univ) ∧ ∀ z, z.1 ∈ time → W z ∈ Ioc (0 : ℝ) 1

/-- Condition (1) of Section 1.5 on each finite closed cylinder. -/
def LocalPower (p : ℝ) (U : ℝ × Space n → ℝ) : Prop :=
  ∀ T R : ℝ, 0 < T → 0 < R →
    MemLp U (ENNReal.ofReal p)
      ((spaceTimeMeasure n).restrict (Icc 0 T ×ˢ Metric.closedBall (0 : Space n) R))

/-- The two traces from the time integrations by parts in (1.3). -/
def initialPairing (ε : ℝ) (f g : SpatialTest n) (ψ : SpacetimeTest n) : ℝ :=
  ε * ∫ x, (g x * ψ (0, x) - f x * dt ψ (0, x))

/-- The integrand of (1.3), including the weight in (6.1). -/
def residual (p : ℝ) (W U : ℝ × Space n → ℝ) (ψ : SpacetimeTest n)
    (z : ℝ × Space n) : ℝ :=
  U z * wave ψ z - W z * |U z| ^ p * ψ z

end Weak

/-- Weak formulation on the closed half-line. No norm or equality is imposed at negative times. -/
structure WeakSolution (p ε : ℝ) (f g : SpatialTest n) (W U : ℝ × Space n → ℝ) : Prop where
  one_lt : 1 < p
  weight : Weak.IsWeight W
  measurable : Measurable ((time ×ˢ (univ : Set (Space n))).domRestrict U)
  localPower : Weak.LocalPower p U
  identity : ∀ ψ : SpacetimeTest n,
    (∫ z, Weak.residual p W U ψ z ∂spaceTimeMeasure n) = Weak.initialPairing ε f g ψ

end Strauss
end
