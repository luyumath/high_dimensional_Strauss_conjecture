module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! Real exponents in (1.4) and (1.7).
The dimension is cast to ℝ before subtraction. -/

@[expose] public section

noncomputable section

namespace Strauss

/-- Conformal exponent, `1.1. -/
def pConf (n : ℕ) (_hn : 1 < n) : ℝ := 1 + 4 / ((n : ℝ) - 1)

/-- The decay exponent in (1.4). -/
def m (n : ℕ) : ℝ := ((n : ℝ) - 1) / 2

/-- The scaling exponent in (1.4). -/
def alpha (p : ℝ) (_hp : 1 < p) : ℝ := 2 / (p - 1)

/-- The Sobolev index in (1.4). -/
def sCrit (n : ℕ) (p : ℝ) (hp : 1 < p) : ℝ := (n : ℝ) / 2 - alpha p hp

/-- The derivative integrability exponent in (1.4). -/
def q (p : ℝ) (_hp : 1 < p) : ℝ := 2 * p / (p + 1)

namespace Ten

/-- The regularity used in Theorem 1.2, formula (1.7). -/
def s (p : ℝ) (_h₂ : 2 ≤ p) (_h₃ : p ≤ 3) : ℝ := 25 / 6 - 2 / (p - 1)

/-- The first spatial exponent in (1.7). -/
def rho0 (p : ℝ) (_h₂ : 2 ≤ p) (_h₃ : p ≤ 3) : ℝ :=
  (1 / 2 - (p + 1) / (10 * p))⁻¹

/-- The second spatial exponent in (1.7). -/
def rho1 (p : ℝ) (_h₂ : 2 ≤ p) (_h₃ : p ≤ 3) : ℝ :=
  10 * p * (p - 1) / (p + 1)

/-- Equality of the two expressions for s in (1.7). -/
theorem s_eq_sCrit (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3) :
    s p h₂ h₃ = sCrit 10 p (lt_of_lt_of_le one_lt_two h₂) - 1 + 1 / 6 := by
  unfold s sCrit alpha
  ring

end Ten
end Strauss
end
