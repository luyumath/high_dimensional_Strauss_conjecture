module

public import Strauss.High.AnnulusMajorant
public import Strauss.High.Indices
public import Strauss.Space
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The linear estimate from reconstruction and the two localized bounds, with complex-valued pieces. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric

namespace Strauss.High.Grid

variable {n : ℕ} {s d y v r t N a b R k D ℓ μ A C : ℝ} {j : ℤ}
variable {V : ℝ × Space n → ℝ} {F : ℤ → ℝ × Space n → ℂ}

theorem free_decay_of_annuli (hn : 11 ≤ n) (hk : 2*m n < k)
    (hD : 2*m n+k+1 < D) (hA : 0 ≤ A)
    (hs : ∀ t ≥ 0, ∀ x, t+R < ‖x‖ → V (t,x) = 0)
    (hsum : ∀ t ≥ 0, ∀ x, HasSum (fun j => F j (t,x)) (V (t,x) : ℂ))
    (hb : ∀ t ≥ 0, ∀ x : Space n, ‖x‖ ≤ t+R → ∀ j,
      ‖F j (t,x)‖ ≤ A*annulusWeight (m n) k D R t ‖x‖ j) :
    ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ < m n → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ∀ x : Space n,
      |V (t,x)| ≤ C*(1+t+‖x‖)^(-m n)*(1+|t-‖x‖|)^(-ℓ) := by
  intro ℓ hl hl'
  have hm : 0 < m n := lt_of_lt_of_le (by norm_num : (0:ℝ) < 5) (five_le_m hn)
  obtain ⟨C,hC,h⟩ := annulus_sum (R := R) hm hl hl' hk hD hA
  refine ⟨C,hC,?_⟩
  intro t ht x
  by_cases hx : t+R < ‖x‖
  · rw [hs t ht x hx, abs_zero]
    positivity
  have hr := not_lt.mp hx
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    h t ht ‖x‖ (norm_nonneg x) hr (hsum t ht x) (hb t ht x hr)

end Strauss.High.Grid
end
