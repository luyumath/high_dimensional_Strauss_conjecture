module

public import Strauss.Ten.Fractional

/-! Lemma 5.A5(4). The smooth regularization at zero and its first three derivatives. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {δ y p : ℝ}

def regBase (δ y : ℝ) : ℝ := y^2 + δ^2

def regPower (p δ y : ℝ) : ℝ := regBase δ y ^ (p/2) - δ^p

theorem regBase_pos (hδ : 0 < δ) (y : ℝ) : 0 < regBase δ y := by
  unfold regBase
  positivity

theorem sq_half_power (hy : 0 ≤ y) (p : ℝ) : (y^2)^(p/2) = y^p := by
  rw [← Real.rpow_natCast_mul hy, Nat.cast_ofNat, show 2*(p/2) = p by ring]

theorem regPower_zero (hδ : 0 < δ) (p : ℝ) : regPower p δ 0 = 0 := by
  rw [regPower, regBase, sq, zero_mul, zero_add, sq_half_power hδ.le, sub_self]

theorem contDiff_regPower (hδ : 0 < δ) (p : ℝ) : ContDiff ℝ ∞ (regPower p δ) := by
  have hb : ContDiff ℝ ∞ (regBase δ) := (contDiff_id.pow 2).add contDiff_const
  exact (hb.rpow_const_of_ne (p := p/2) (fun y ↦ (regBase_pos hδ y).ne')).sub contDiff_const

theorem hasDerivAt_regBase_pow (hδ : 0 < δ) (q y : ℝ) :
    HasDerivAt (fun x ↦ regBase δ x ^ q) (2*y*q*regBase δ y^(q-1)) y := by
  have hb : HasDerivAt (regBase δ) (2*y) y := by
    exact ((hasDerivAt_pow 2 y).add_const (δ^2)).congr_deriv (by norm_num)
  exact hb.rpow_const (Or.inl (regBase_pos hδ y).ne')

theorem hasDerivAt_regPower (hδ : 0 < δ) (p y : ℝ) :
    HasDerivAt (regPower p δ) (p*y*regBase δ y^(p/2-1)) y := by
  exact ((hasDerivAt_regBase_pow hδ (p/2) y).sub_const (δ^p)).congr_deriv (by ring)

theorem regPower_first (hδ : 0 < δ) (p : ℝ) :
    iteratedDeriv 1 (regPower p δ) = fun y ↦ p*y*regBase δ y^(p/2-1) := by
  rw [iteratedDeriv_one]
  exact funext fun y ↦ (hasDerivAt_regPower hδ p y).deriv

theorem regPower_second (hδ : 0 < δ) (p : ℝ) :
    iteratedDeriv 2 (regPower p δ) = fun y ↦
      p*regBase δ y^(p/2-1) + p*(p-2)*y^2*regBase δ y^(p/2-2) := by
  rw [show (2:ℕ) = 1+1 by rfl, iteratedDeriv_succ, regPower_first hδ]
  funext y
  have h := (((hasDerivAt_id' y).const_mul p).mul
    (hasDerivAt_regBase_pow hδ (p/2-1) y)).deriv
  rw [show p/2-1-1 = p/2-2 by ring] at h
  exact h.trans (by ring)

theorem regPower_third (hδ : 0 < δ) (p : ℝ) :
    iteratedDeriv 3 (regPower p δ) = fun y ↦
      3*p*(p-2)*y*regBase δ y^(p/2-2) + p*(p-2)*(p-4)*y^3*regBase δ y^(p/2-3) := by
  rw [iteratedDeriv_succ (n := 2), regPower_second hδ]
  funext y
  have h := (((hasDerivAt_regBase_pow hδ (p/2-1) y).const_mul p).add
    (((hasDerivAt_pow 2 y).const_mul (p*(p-2))).mul
      (hasDerivAt_regBase_pow hδ (p/2-2) y))).deriv
  rw [show p/2-1-1 = p/2-2 by ring, show p/2-2-1 = p/2-3 by ring] at h
  exact h.trans (by norm_num; ring)

end Strauss.Ten
