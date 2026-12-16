module

public import Strauss.Weak.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Strauss.Weak.TestDerivatives
import PDE.Spaces.Sobolev.Foundations.VectorValued.LpClosure

/-! The weak spatial derivative identity of Section 1.5 and its limit in Section 4.1. -/

@[expose] public section

open MeasureTheory Set TopologicalSpace
open scoped Topology

namespace Strauss
namespace Weak

variable {n : ℕ} {r : ℝ}

/-- The i-th distributional derivative, expressed using the Lʳ classes.
The test functions and integrals are on the whole of Euclidean space. -/
def HasSpatialDerivative (i : Fin n) (f g : Lp ℝ (ENNReal.ofReal r) (volume : Measure (Space n))) :
    Prop :=
  ∀ φ : SpatialTest n, (∫ x, f x * spatialDeriv i φ x) = -(∫ x, g x * φ x)

theorem integrable_spatial_test (hr : 1 ≤ r)
    (f : Lp ℝ (ENNReal.ofReal r) (volume : Measure (Space n))) (φ : SpatialTest n) :
    Integrable (fun x => f x * φ x) volume :=
  ((Lp.memLp f).locallyIntegrable (ENNReal.one_le_ofReal.mpr hr)).integrable_smul_right_of_hasCompactSupport
    φ.continuous φ.hasCompactSupport

private theorem spatial_iff (hr : 1 ≤ r) (i : Fin n)
    (f g : Lp ℝ (ENNReal.ofReal r) (volume : Measure (Space n))) :
    HasSpatialDerivative i f g ↔
      SobolevSpace.VectorValued.HasWeakDerivativeOn (⊤ : Opens (Space n)) [i] f g :=
  have hc (φ : SpatialTest n) (x : Space n) :
      PDE.iteratedPartialDeriv [i] φ.toFun x = spatialDeriv i φ x :=
    (spatialDeriv_apply i φ x).symm
  have hl (u : Lp ℝ (ENNReal.ofReal r) (volume : Measure (Space n))) :
      LocallyIntegrableOn u (⊤ : Opens (Space n)) volume :=
    locallyIntegrableOn_univ.mpr ((Lp.memLp u).locallyIntegrable (ENNReal.one_le_ofReal.mpr hr))
  ⟨fun h => ⟨hl f, hl g, fun φ => by
      simpa only [hc, SobolevSpace.domainMeasure, Opens.coe_top, Measure.restrict_univ,
        List.length_cons, List.length_nil, zero_add, pow_one, smul_eq_mul, neg_one_mul,
        mul_comm] using h φ⟩,
    fun h φ => by
      simpa only [hc, SobolevSpace.domainMeasure, Opens.coe_top, Measure.restrict_univ,
        List.length_cons, List.length_nil, zero_add, pow_one, smul_eq_mul, neg_one_mul,
        mul_comm] using h.integral_identity φ⟩

/-- The graph is closed in Lʳ × Lʳ, including r = 1. -/
theorem isClosed_spatialDerivative (hr : 1 ≤ r) (i : Fin n) :
    letI : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.mpr hr⟩
    IsClosed {y : Lp ℝ (ENNReal.ofReal r) (volume : Measure (Space n)) ×
      Lp ℝ (ENNReal.ofReal r) (volume : Measure (Space n)) | HasSpatialDerivative i y.1 y.2} :=
  letI : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.mpr hr⟩
  let P (μ : Measure (Space n)) := IsClosed {y : Lp ℝ (ENNReal.ofReal r) μ ×
      Lp ℝ (ENNReal.ofReal r) μ |
      SobolevSpace.VectorValued.HasWeakDerivativeOn (⊤ : Opens (Space n)) [i] y.1 y.2}
  have hp : P (SobolevSpace.domainMeasure n (⊤ : Opens (Space n))) :=
    SobolevSpace.VectorValued.isClosed_hasWeakDerivativeOn
      (F := ℝ) (p := ENNReal.ofReal r) (⊤ : Opens (Space n)) [i]
  have he : SobolevSpace.domainMeasure n (⊤ : Opens (Space n)) = volume :=
    Measure.restrict_univ
  have hvol : P volume := Eq.mp (congrArg P he) hp
  by simpa only [P, spatial_iff hr i] using hvol

/-- Section 4.1, passage to the limit in the weak spatial derivative. -/
theorem HasSpatialDerivative.of_tendsto (hr : 1 ≤ r) (i : Fin n)
    {f g : ℕ → Lp ℝ (ENNReal.ofReal r) (volume : Measure (Space n))}
    {u v : Lp ℝ (ENNReal.ofReal r) (volume : Measure (Space n))}
    (h : ∀ j, HasSpatialDerivative i (f j) (g j)) :
    letI : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.mpr hr⟩
    Filter.Tendsto f Filter.atTop (𝓝 u) → Filter.Tendsto g Filter.atTop (𝓝 v) →
      HasSpatialDerivative i u v :=
  letI : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.mpr hr⟩
  fun hf hg =>
    (isClosed_spatialDerivative hr i).mem_of_tendsto
      (hf.prodMk_nhds hg) (Filter.Eventually.of_forall h)

end Weak

end Strauss
end
