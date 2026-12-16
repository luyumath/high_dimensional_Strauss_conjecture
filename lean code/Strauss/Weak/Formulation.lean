module

public import Strauss.Weak.LocalPower
public import Strauss.Weak.Weights

/-! The iterated integrals of (1.3) and their weighted version in (6.1). -/

public section

open MeasureTheory Set

namespace Strauss

variable {n : ℕ} {p ε : ℝ} {f g : SpatialTest n} {W U : ℝ × Space n → ℝ}

/-- Fubini for the residual. The proof of integrability precedes the equality. -/
theorem Weak.LocalPower.integral_residual (h : Weak.LocalPower p U) (hp : 1 < p)
    (hW : Weak.IsWeight W) (ψ : SpacetimeTest n) :
    (∫ z, Weak.residual p W U ψ z ∂spaceTimeMeasure n) =
      ∫ t in time, ∫ x, U (t, x) * Weak.wave ψ (t, x) -
        W (t, x) * |U (t, x)| ^ p * ψ (t, x) :=
  integral_prod (μ := volume.restrict time) (ν := (volume : Measure (Space n)))
    (Weak.residual p W U ψ) (h.integrable_residual hp hW ψ)

/-- With a jointly measurable representative of a continuous Lᵖ curve, it remains to
prove just the displayed identity on the closed time half-line. -/
theorem WeakSolution.iff_of_curve {u : ℝ → Lp ℝ (ENNReal.ofReal p) (volume : Measure (Space n))}
    (hp : 1 < p) (hW : Weak.IsWeight W)
    (hm : Measurable ((time ×ˢ (univ : Set (Space n))).domRestrict U))
    (h : Weak.RepresentsOn p time u U) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
    ContinuousOn u time →
      (WeakSolution p ε f g W U ↔ ∀ ψ : SpacetimeTest n,
        (∫ t in time, ∫ x, U (t, x) * Weak.wave ψ (t, x) -
          W (t, x) * |U (t, x)| ^ p * ψ (t, x)) =
          ε * ∫ x, (g x * ψ (0, x) - f x * Weak.dt ψ (0, x))) :=
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  fun hu =>
    have hL := h.localPower hp.le hm hu
    have hi := hL.integral_residual hp hW
    ⟨fun hv ψ => (hi ψ).symm.trans (hv.identity ψ),
      fun hv => ⟨hp, hW, hm, hL, fun ψ => (hi ψ).trans (hv ψ)⟩⟩

/-- At W = 1 this is exactly (1.3), with no restriction at t = 0 on either trace. -/
theorem WeakSolution.unweighted_identity (h : WeakSolution p ε f g (fun _ => 1) U)
    (ψ : SpacetimeTest n) :
    (∫ t in time, ∫ x, U (t, x) * Weak.wave ψ (t, x) - |U (t, x)| ^ p * ψ (t, x)) =
      ε * ∫ x, (g x * ψ (0, x) - f x * Weak.dt ψ (0, x)) := by
  simpa only [one_mul, Weak.initialPairing] using
    (h.localPower.integral_residual h.one_lt h.weight ψ).symm.trans (h.identity ψ)

end Strauss
end
