module

public import Strauss.High.WeightCylinder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The amplitude identities for the two weighted powers. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {a b p t s L R T σ τ w A B : ℝ}
variable {x y : Space n} {z z' : ℝ × Space n} {i : Index n}


def weightAmplitude (p w : ℝ) : ℝ := w ^ (-(1 / (p-1)))

theorem one_le_weightAmplitude (hp : 1 < p) (hw : w ∈ Ioc (0:ℝ) 1) :
    1 ≤ weightAmplitude p w := by
  have hd := sub_pos.mpr hp
  exact (Real.rpow_zero w).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge hw.1 hw.2 (neg_nonpos.mpr (by positivity)))

theorem weightAmplitude_cancel (hp : 1 < p) (hw : 0 < w) :
    w * (weightAmplitude p w)^(p-1) = 1 ∧ (weightAmplitude p w)^(1-p) = w := by
  have hd := (sub_pos.mpr hp).ne'
  unfold weightAmplitude
  rw [← Real.rpow_mul hw.le, ← Real.rpow_mul hw.le,
    show -(1 / (p-1)) * (p-1) = (-1:ℝ) by field_simp,
    show -(1 / (p-1)) * (1-p) = (1:ℝ) by field_simp; ring,
    Real.rpow_neg_one, mul_inv_cancel₀ hw.ne', Real.rpow_one]
  exact ⟨rfl,rfl⟩

theorem weightAmplitude_powers (hp : 1 < p) (hw : 0 < w) :
    let A := weightAmplitude p w
    w*A^p = A ∧ w^(1/(p+1))*A^(q p hp) = A := by
  intro A
  have hA : 0 < A := Real.rpow_pos_of_pos hw _
  have h₁ : w*A^(p-1) = 1 := (weightAmplitude_cancel hp hw).1
  have hd : 0 < p+1 := by linarith
  have hq : q p hp - 1 = (p-1)*(1/(p+1)) := by
    unfold q
    field_simp
    ring
  have h₂ : w^(1/(p+1))*A^(q p hp-1) = 1 := by
    rw [hq, Real.rpow_mul hA.le, ← Real.mul_rpow hw.le (Real.rpow_nonneg hA.le _),
      h₁, Real.one_rpow]
  constructor
  · calc
      _ = w*(A^(p-1)*A) := by rw [← Real.rpow_add_one hA.ne',sub_add_cancel]
      _ = A := by rw [← mul_assoc,h₁,one_mul]
  · calc
      _ = w^(1/(p+1))*(A^(q p hp-1)*A) := by rw [← Real.rpow_add_one hA.ne',sub_add_cancel]
      _ = A := by rw [← mul_assoc,h₂,one_mul]

end Strauss.High.Grid
end
