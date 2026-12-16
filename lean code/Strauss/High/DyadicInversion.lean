module

public import Strauss.High.RadianInverse
public import Strauss.High.DecayFromAnnuli
public import Strauss.High.AnnulusOverlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reconstruction with the radian phase followed by summation of the localized estimates. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {F : Space n → ℂ} {A R k D : ℝ}
variable {V : ℝ × Space n → ℝ} {H : ℝ → Space n → ℂ}

theorem inverseRadian_sum (hn : 0 < n) (hi : Integrable F) (x : Space n) :
    HasSum (fun j => inverseRadian (annulusPart F j) x) (inverseRadian F x) := by
  have hs := annulusPart_integrals hn (inversePhase_integrable hi x)
  refine (hs.const_smul (((2*Real.pi)^n : ℝ)⁻¹)).congr_fun ?_
  intro j
  simp only [inverseRadian, annulusPart, mul_smul_comm]

theorem inverseRadian_partition (hn : 0 < n) (hc : Continuous F) (hf : Integrable F)
    (hi : Integrable (forwardRadian F)) (x : Space n) :
    HasSum (fun j => inverseRadian (annulusPart (forwardRadian F) j) x) (F x) := by
  simpa only [inverseRadian_forward hc hf hi] using inverseRadian_sum hn hi x

theorem free_decay_of_pieces (hn : 11 ≤ n) (hk : 2*m n < k)
    (hD : 2*m n+k+1 < D) (hA : 0 ≤ A)
    (hs : ∀ t ≥ 0, ∀ x, t+R < ‖x‖ → V (t,x) = 0)
    (hi : ∀ t ≥ 0, Integrable (H t))
    (hv : ∀ t ≥ 0, ∀ x, inverseRadian (H t) x = (V (t,x) : ℂ))
    (hb : ∀ t ≥ 0, ∀ x : Space n, ‖x‖ ≤ t+R → ∀ j,
      ‖inverseRadian (annulusPart (H t) j) x‖ ≤ A*annulusWeight (m n) k D R t ‖x‖ j) :
    ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ < m n → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ∀ x : Space n,
      |V (t,x)| ≤ C*(1+t+‖x‖)^(-m n)*(1+|t-‖x‖|)^(-ℓ) := by
  refine free_decay_of_annuli (F := fun j z => inverseRadian (annulusPart (H z.1) j) z.2)
    hn hk hD hA hs ?_ hb
  intro t ht x
  rw [← hv t ht x]
  exact inverseRadian_sum (by omega) (hi t ht) x

end Strauss.High.Grid
end
