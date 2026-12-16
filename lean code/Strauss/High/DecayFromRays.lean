module

public import Strauss.High.RadialSphere
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Passing from the two radial amplitudes to the free wave estimate. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open scoped RealInnerProductSpace
variable {n k : ℕ} {A N t R D : ℝ} {x : Space n}
variable {V : ℝ × Space n → ℝ} {H : ℝ → Space n → ℂ}


def RayRepresentation (k : ℕ) (A N t : ℝ) (x : Space n) (v : ℂ) : Prop :=
  ∃ a b : sphere (0 : Space n) 1 → ℝ → ℂ,
    RayBounds k A a ∧ RayBounds k A b ∧
    v = (∫ y, radialIntegral (N*(⟪x,(y : Space n)⟫+t)) (a y)
        ∂(volume : Measure (Space n)).toSphere) +
      (∫ y, radialIntegral (N*(⟪x,(y : Space n)⟫-t)) (b y)
        ∂(volume : Measure (Space n)).toSphere)

theorem free_decay_of_rays (hn : 11 ≤ n) (hk : 2*m n < (k:ℝ))
    (hD : 2*m n+k+1 < D) (hA : 0 ≤ A)
    (hs : ∀ t ≥ 0, ∀ x, t+R < ‖x‖ → V (t,x) = 0)
    (hi : ∀ t ≥ 0, Integrable (H t))
    (hv : ∀ t ≥ 0, ∀ x, inverseRadian (H t) x = (V (t,x) : ℂ))
    (hr : ∀ t ≥ 0, ∀ x : Space n, ∀ j : ℤ,
      let N := (2:ℝ)^j
      RayRepresentation k (A*N^(2*m n)*(1+N)^(-D)) N t x
        (inverseRadian (annulusPart (H t) j) x)) :
    ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ < m n → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ∀ x : Space n,
      |V (t,x)| ≤ C*(1+t+‖x‖)^(-m n)*(1+|t-‖x‖|)^(-ℓ) := by
  refine free_decay_of_caps hn hk hD (A := 2*((2:ℝ)^k * (3/2 * A)))
    (by positivity) hs hi hv ?_
  intro t ht x _ j N
  obtain ⟨a, b, ha, hb, he⟩ := hr t ht x j
  have hN : 0 ≤ N := by unfold N; positivity
  rw [he]
  exact (rays_to_cap hN ha hb x t).trans_eq (by dsimp only [N]; ring)

end Strauss.High.Grid
end
