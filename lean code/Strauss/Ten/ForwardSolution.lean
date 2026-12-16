module

public import Strauss.Ten.InitialValues
public import Strauss.Ten.BoundedEnergy
public import Strauss.Ten.RealUnique

/-! The positive-time conclusions of Theorem 1.2, with an explicit measurable representative. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set Metric
open scoped ContDiff

namespace Strauss.Ten
open Strauss.Free

/-- The common L² realization uses complex Fourier coordinates. Reality of both traces
and agreement of every section with the real representative are part of the conclusion. -/
structure ForwardSolution (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3) (C ε : ℝ)
    {f g : Space 10 → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (u : ℝ × Space 10 → ℝ) (U V : ℝ → L2 10) : Prop where
  sections : RealSections u U
  real_velocity : ∀ t ≥ 0, AEReal (⇑(V t))
  trace : ∀ T > 0, HasTimeTrace (s p h₂ h₃) U V (Icc 0 T)
  position : U 0 = (ε:ℂ) • smoothInitial hf hfc
  speed : V 0 = (ε:ℂ) • smoothInitial hg hgc
  cylinder : ∀ T > 0, ∀ R > 0, cylinderMass p u T R < ⊤
  tests : ∀ ψ : ℝ × Space 10 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    Integrable (weakTerm p u ψ) (spaceTimeMeasure 10) ∧
    (∫ t, ∫ x, u (t,x) * testBox ψ (t,x) - absPower p (u (t,x)) * ψ (t,x) ∂volume ∂timeMeasure) =
      ε * ∫ x, g x * ψ (0,x) - f x * testDt ψ (0,x)
  path : ∃ v : TenPath p h₂ h₃, InTenBesov p h₂ h₃ v timeMeasure ∧
    PathSections p h₂ h₃ v u timeMeasure ∧
    pathSize p h₂ h₃ v timeMeasure ≤
      ENNReal.ofReal (tenRadius p h₂ h₃ ε (smoothInitial hf hfc) (smoothInitial hg hgc))
  equation : ∀ t ≥ 0, U t =
    wave t ((ε:ℂ) • smoothInitial hf hfc) ((ε:ℂ) • smoothInitial hg hgc) +
      duhamel (sectionForce p u) t
  bound : spacetimeSize p h₂ h₃ U ≤
    ENNReal.ofReal (C * ε * dataSize (s p h₂ h₃) (smoothInitial hf hfc) (smoothInitial hg hgc))
  energy : ∀ t ≥ 0,
    let M := tenRadius p h₂ h₃ ε (smoothInitial hf hfc) (smoothInitial hg hgc)
    hsNorm (s p h₂ h₃) (V t) + hsGradNorm (s p h₂ h₃) (U t) ≤
      2 * tenC₁ p h₂ h₃ * (M + M^p)
  support : ∀ R > 0, tsupport f ∪ tsupport g ⊆ ball 0 R →
    ∀ t ≥ 0, InRadius (R+t) (⇑(U t))

end Strauss.Ten
