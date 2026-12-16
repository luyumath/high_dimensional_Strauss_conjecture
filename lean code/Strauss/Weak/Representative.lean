module

public import Strauss.Weak.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

open MeasureTheory Set

namespace Strauss
namespace Weak

/-- Spatial almost-everywhere equality at *each* time of the specified interval. -/
def RepresentsOn {n : ℕ} (r : ℝ) (I : Set ℝ)
    (u : ℝ → Lp ℝ (ENNReal.ofReal r) (volume : Measure (Space n)))
    (U : ℝ × Space n → ℝ) : Prop :=
  ∀ t ∈ I, (fun x ↦ U (t, x)) =ᵐ[volume] (u t : Space n → ℝ)

-- The proof uses the representatives at every time. Only spatial equality is a.e.
theorem sameCurveOn (n : ℕ) (r : ℝ) (hr : 1 ≤ r)
    (I : Set ℝ) (hI : MeasurableSet I) (hcl : I ⊆ closure (interior I)) :
    letI : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.mpr hr⟩
    ∀ (u v : ℝ → Lp ℝ (ENNReal.ofReal r) (volume : Measure (Space n)))
      (U V : ℝ × Space n → ℝ), ContinuousOn u I → ContinuousOn v I →
      RepresentsOn r I u U → RepresentsOn r I v V →
      U =ᵐ[(volume.restrict I).prod volume] V → EqOn u v I :=
  letI : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.mpr hr⟩
  fun u v U V hu hv hU hV hUV ↦
    have hsec := Measure.ae_ae_eq_curry_of_prod (f := U) (g := V) hUV
    have heq : u =ᵐ[volume.restrict I] v :=
      ((ae_restrict_mem hI).and hsec).mono fun t h ↦
        Lp.ext (((hU t h.1).symm.trans h.2).trans (hV t h.1))
    Measure.eqOn_of_ae_eq heq hu hv hcl

-- Test the project's actual half-line product measure including t = 0.
theorem sameCurve (n : ℕ) (r : ℝ) (hr : 1 ≤ r) :
    letI : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.mpr hr⟩
    ∀ (u v : ℝ → Lp ℝ (ENNReal.ofReal r) (volume : Measure (Space n)))
      (U V : ℝ × Space n → ℝ), ContinuousOn u time → ContinuousOn v time →
      RepresentsOn r time u U → RepresentsOn r time v V →
      U =ᵐ[spaceTimeMeasure n] V → EqOn u v time :=
  sameCurveOn n r hr time measurableSet_Ici (by simp [time, closure_Ioi])

theorem sameCurveIcc (n : ℕ) (r : ℝ) (hr : 1 ≤ r) (T : ℝ) (hT : 0 < T) :
    letI : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.mpr hr⟩
    ∀ (u v : ℝ → Lp ℝ (ENNReal.ofReal r) (volume : Measure (Space n)))
      (U V : ℝ × Space n → ℝ), ContinuousOn u (Icc 0 T) → ContinuousOn v (Icc 0 T) →
      RepresentsOn r (Icc 0 T) u U → RepresentsOn r (Icc 0 T) v V →
      U =ᵐ[(volume.restrict (Icc 0 T)).prod volume] V → EqOn u v (Icc 0 T) :=
  sameCurveOn n r hr (Icc 0 T) measurableSet_Icc (closure_interior_Icc hT.ne).symm.subset

end Weak

end Strauss
end
