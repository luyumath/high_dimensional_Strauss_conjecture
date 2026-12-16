module

public import Strauss.Weak.LocalPower
import PDE.Analysis.MeasureTheory.Lp.JointRepresentative.Basic

/-! Lemma 1.A2 for time-continuous curves, using PDEAtlas 5937d4df. -/

public section

open MeasureTheory Set

namespace Strauss
namespace Weak

/-- Auxiliary lemma 1.A2. The exceptional spatial set may depend on t.
We extend v constantly to the left of 0, without restricting its values on the time domain. -/
theorem curveRep (n : ℕ) (r : ℝ) (hr : 1 ≤ r) :
    letI : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.mpr hr⟩
    ∀ v : ℝ → Lp ℝ (ENNReal.ofReal r) (volume : Measure (Space n)),
      ContinuousOn v time →
        ∃ U : ℝ × Space n → ℝ,
          Measurable ((time ×ˢ (univ : Set (Space n))).domRestrict U) ∧
          RepresentsOn r time v U :=
  letI : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.mpr hr⟩
  fun v hv =>
    have he : Continuous (v ∘ fun t : ℝ => max t 0) :=
      hv.comp_continuous (continuous_id.max continuous_const) fun _ => le_max_right _ _
    let ⟨U, hm, hs⟩ := he.stronglyMeasurable.exists_stronglyMeasurable_jointLpRepresentative
    ⟨U, hm.measurable.comp measurable_subtype_coe, fun t ht => by
      simpa only [Function.comp_apply, max_eq_left (show 0 ≤ t from ht)] using hs t⟩

end Weak
end Strauss
