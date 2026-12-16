module

public import Strauss.Parameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exponents in (1.4), (2.1) and (2.2) for Theorems 1.1 and 1.3. -/

public section

namespace Strauss.High

/-- The strict conformal bound supplies the domain of `alpha` and `q`. -/
theorem one_lt_of_pConf_lt {n : ℕ} {hn : 1 < n} {p : ℝ} (hp : pConf n hn < p) : 1 < p :=
  lt_trans (lt_add_of_pos_right 1
    (div_pos (by norm_num : (0 : ℝ) < 4) (sub_pos.mpr (Nat.one_lt_cast.mpr hn)))) hp

/-- The exponent comparison in (1.4), with both denominators positive. -/
theorem pConf_lt_iff_alpha_lt_m {n : ℕ} {p : ℝ} (hn : 1 < n) (hp : 1 < p) :
    pConf n hn < p ↔ alpha p hp < m n :=
  have hd : 0 < (n : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hn)
  calc
    pConf n hn < p ↔ 4 / ((n : ℝ) - 1) < p - 1 := lt_sub_iff_add_lt'.symm
    _ ↔ 4 < (p - 1) * ((n : ℝ) - 1) := div_lt_iff₀ hd
    _ ↔ 2 * 2 < ((n : ℝ) - 1) * (p - 1) := by norm_num [mul_comm]
    _ ↔ alpha p hp < m n := (div_lt_div_iff₀ (sub_pos.mpr hp) zero_lt_two).symm

/-- First difference in Section 1.5. -/
theorem q_sub_one {p : ℝ} (hp : 1 < p) :
    q p hp - 1 = (p - 1) / (p + 1) :=
  have hd : 0 < p + 1 := add_pos (zero_lt_one.trans hp) zero_lt_one
  (div_sub_one hd.ne').trans (congrArg (· / (p + 1)) (by ring))

theorem p_sub_q {p : ℝ} (hp : 1 < p) :
    p - q p hp = p * (p - 1) / (p + 1) :=
  have hd : 0 < p + 1 := add_pos (zero_lt_one.trans hp) zero_lt_one
  (sub_div' hd.ne').trans (congrArg (· / (p + 1)) (by ring))

/-- The ratio in Section 1.5, used in the convergence estimates in Section 4.1. -/
theorem p_div_q {p : ℝ} (hp : 1 < p) : p / q p hp = (p + 1) / 2 :=
  calc
    p / q p hp = p * (p + 1) / (2 * p) := div_div_eq_mul_div _ _ _
    _ = (p + 1) / 2 :=
      (div_eq_div_iff (mul_ne_zero two_ne_zero (zero_lt_one.trans hp).ne') two_ne_zero).mpr
        (by ring)

/-- The integrability range of the first derivatives. -/
theorem q_bounds {p : ℝ} (hp : 1 < p) : 1 < q p hp ∧ q p hp < min p 2 :=
  have hp₀ := zero_lt_one.trans hp
  have hd : 0 < p + 1 := add_pos hp₀ zero_lt_one
  have hq : 1 < q p hp :=
    sub_pos.mp ((q_sub_one hp).symm ▸ div_pos (sub_pos.mpr hp) hd)
  have hqp : q p hp < p :=
    sub_pos.mp ((p_sub_q hp).symm ▸ div_pos (mul_pos hp₀ (sub_pos.mpr hp)) hd)
  have hq₂ : q p hp < 2 := (div_lt_iff₀ hd).mpr (by linarith)
  ⟨hq, lt_min hqp hq₂⟩

/-- The lower bound for the decay exponent in dimension at least eleven. -/
theorem five_le_m {n : ℕ} (hn : 11 ≤ n) : 5 ≤ m n :=
  have hn' : (11 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  (le_div_iff₀ zero_lt_two).mpr (by linarith only [hn'])

/-- Common exponent of the two local integrals in (2.1)–(2.2). -/
@[expose] noncomputable def nu (n : ℕ) (p : ℝ) (hp : 1 < p) : ℝ :=
  (n : ℝ) - 2 - alpha p hp

theorem nu_pos {n : ℕ} {p : ℝ} {hp : 1 < p} (hn : 11 ≤ n) (ha : alpha p hp < m n) :
    0 < nu n p hp :=
  calc
    (0 : ℝ) < m n - 1 := by linarith only [five_le_m hn]
    _ < 2 * m n - 1 - alpha p hp := by linarith only [ha]
    _ = nu n p hp := by
        change 2 * (((n : ℝ) - 1) / 2) - 1 - alpha p hp = (n : ℝ) - 2 - alpha p hp
        ring

/-- The first strict inequality of (2.2), using the margin in Section 2.1. -/
theorem dim_add_one_lt_mul_p {n : ℕ} {p : ℝ} (hn : 11 ≤ n)
    (hp : pConf n (by omega) < p) : (n : ℝ) + 1 < ((n : ℝ) - 2) * p :=
  have hn' : (11 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hd : 0 < (n : ℝ) - 1 := by linarith only [hn']
  have h₂ : 0 < (n : ℝ) - 2 := by linarith only [hn']
  sub_pos.mp <| calc
    (0 : ℝ) < ((n : ℝ) - 5) / (n - 1) := div_pos (by linarith only [hn']) hd
    _ = 4 * ((n : ℝ) - 2) / (n - 1) - 3 :=
      (congrArg (· / ((n : ℝ) - 1)) (by ring)).trans (div_sub' hd.ne').symm
    _ = ((n : ℝ) - 2) * (1 + 4 / (n - 1)) - (n + 1) := by ring
    _ < ((n : ℝ) - 2) * p - (n + 1) :=
      sub_lt_sub_right (mul_lt_mul_of_pos_left hp h₂) _

/-- The second strict inequality of (2.2) after clearing the positive denominator. -/
theorem dim_lt_mul_q_iff (n : ℕ) {p : ℝ} (hp : 1 < p) :
    (n : ℝ) < ((n : ℝ) - 1) * q p hp ↔ (n : ℝ) < ((n : ℝ) - 2) * p :=
  have hd : 0 < p + 1 := add_pos (zero_lt_one.trans hp) zero_lt_one
  calc
    (n : ℝ) < ((n : ℝ) - 1) * q p hp ↔ (n : ℝ) * (p + 1) < (n - 1) * (2 * p) := by
      rw [q, ← mul_div_assoc, lt_div_iff₀ hd]
    _ ↔ (n : ℝ) < ((n : ℝ) - 2) * p :=
      ⟨fun h => by linarith only [h], fun h => by linarith only [h]⟩

/-- Equality of the derivative and function exponents before subtracting from `n`. -/
theorem alpha_add_one_mul_q {p : ℝ} (hp : 1 < p) :
    (alpha p hp + 1) * q p hp = alpha p hp * p :=
  have hd : 0 < p + 1 := add_pos (zero_lt_one.trans hp) zero_lt_one
  calc
    (alpha p hp + 1) * q p hp = (p + 1) / (p - 1) * (2 * p / (p + 1)) :=
      congrArg (· * q p hp) ((div_add_one (sub_pos.mpr hp).ne').trans
        (congrArg (· / (p - 1)) (by ring)))
    _ = 2 * p / (p - 1) := div_mul_div_cancel₀' hd.ne' _ _
    _ = alpha p hp * p := (div_mul_eq_mul_div 2 (p - 1) p).symm

theorem alpha_mul_p {p : ℝ} (hp : 1 < p) : alpha p hp * p = alpha p hp + 2 :=
  calc
    alpha p hp * p = 2 * p / (p - 1) := div_mul_eq_mul_div _ _ _
    _ = (2 + 2 * (p - 1)) / (p - 1) := congrArg (· / (p - 1)) (by ring)
    _ = alpha p hp + 2 := (div_add' 2 2 (p - 1) (sub_pos.mpr hp).ne').symm

/-- All the inequalities and scaling identities in (2.1) and (2.2). -/
theorem highIndices (n : ℕ) (p : ℝ) (hn : 11 ≤ n) (hp : pConf n (by omega) < p) :
    let hp₁ := one_lt_of_pConf_lt hp
    0 < alpha p hp₁ ∧ alpha p hp₁ < m n ∧ 5 ≤ m n ∧
    1 < q p hp₁ ∧ q p hp₁ < min p 2 ∧ 0 < nu n p hp₁ ∧
    (n : ℝ) + 1 < ((n : ℝ) - 2) * p ∧ (n : ℝ) < ((n : ℝ) - 1) * q p hp₁ ∧
    (n : ℝ) - alpha p hp₁ * p = nu n p hp₁ ∧
    (n : ℝ) - (alpha p hp₁ + 1) * q p hp₁ = nu n p hp₁ :=
  let hp₁ := one_lt_of_pConf_lt hp
  have ha : 0 < alpha p hp₁ := div_pos zero_lt_two (sub_pos.mpr hp₁)
  have ham := (pConf_lt_iff_alpha_lt_m (n := n) (by omega) hp₁).mp hp
  have hq := q_bounds hp₁
  have hν := nu_pos hn ham
  have hnp := dim_add_one_lt_mul_p hn hp
  have hnq := (dim_lt_mul_q_iff n hp₁).mpr ((lt_add_of_pos_right _ zero_lt_one).trans hnp)
  have hmass : (n : ℝ) - alpha p hp₁ * p = nu n p hp₁ :=
    calc
      (n : ℝ) - alpha p hp₁ * p = (n : ℝ) - (alpha p hp₁ + 2) :=
        congrArg ((n : ℝ) - ·) (alpha_mul_p hp₁)
      _ = (n : ℝ) - 2 - alpha p hp₁ := by ring
  have hderiv := (congrArg ((n : ℝ) - ·) (alpha_add_one_mul_q hp₁)).trans hmass
  ⟨ha, ham, five_le_m hn, hq.1, hq.2, hν, hnp, hnq, hmass, hderiv⟩

end Strauss.High
