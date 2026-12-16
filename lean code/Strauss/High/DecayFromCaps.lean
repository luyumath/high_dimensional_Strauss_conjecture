module

public import Strauss.High.CapReflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The angular bound and dyadic summation after radial integration by parts. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open scoped RealInnerProductSpace
variable {n : ℕ} {μ k P Y N r t R v D A C : ℝ}
variable {x : Space n}
variable {V : ℝ × Space n → ℝ} {H : ℝ → Space n → ℂ}

theorem cap_to_piece (hn : 11 ≤ n) (hk : 2*m n < k) (hA : 0 ≤ A)
    (hx : ‖x‖ ≤ t+R) (D : ℝ) (j : ℤ) :
    let N := (2:ℝ)^j
    A*N^(2*m n)*(1+N)^(-D)*sphereCap k N t x ≤
      (A*sphereCapConstant n k)*annulusWeight (m n) k D R t ‖x‖ j := by
  intro N
  have hN : 0 ≤ N := by unfold N; positivity
  have hm := five_le_m hn
  have hc := sphereCap_le (by omega) (by linarith) (by linarith : m n < k) hN hx
  apply (mul_le_mul_of_nonneg_left hc
    (show 0 ≤ A*N^(2*m n)*(1+N)^(-D) by positivity)).trans_eq
  dsimp only [N, annulusWeight]
  ring

theorem free_decay_of_caps (hn : 11 ≤ n) (hk : 2*m n < k)
    (hD : 2*m n+k+1 < D) (hA : 0 ≤ A)
    (hs : ∀ t ≥ 0, ∀ x, t+R < ‖x‖ → V (t,x) = 0)
    (hi : ∀ t ≥ 0, Integrable (H t))
    (hv : ∀ t ≥ 0, ∀ x, inverseRadian (H t) x = (V (t,x) : ℂ))
    (hcap : ∀ t ≥ 0, ∀ x : Space n, ‖x‖ ≤ t+R → ∀ j : ℤ,
      let N := (2:ℝ)^j
      ‖inverseRadian (annulusPart (H t) j) x‖ ≤
        A*N^(2*m n)*(1+N)^(-D)*sphereCap k N t x) :
    ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ < m n → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ∀ x : Space n,
      |V (t,x)| ≤ C*(1+t+‖x‖)^(-m n)*(1+|t-‖x‖|)^(-ℓ) :=
  free_decay_of_pieces hn hk hD (mul_nonneg hA (sphereCapConstant_nonneg n k)) hs hi hv
    (fun t ht x hx j => (hcap t ht x hx j).trans (cap_to_piece hn hk hA hx D j))

end Strauss.High.Grid
end
