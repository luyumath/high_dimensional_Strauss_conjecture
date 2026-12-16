module

public import Strauss.High.BarrierBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Vanishing value and all first and second derivatives, including mixed directions. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p a m₀ R b y r s t χ d : ℝ}
variable {x : Space n} {z : ℝ × Space n}
variable {u w : ℝ × Space n → ℝ}

theorem forwardD_mul (hw : ContDiffOn ℝ 1 w (forwardDomain n))
    (hu : ContDiffOn ℝ 1 u (forwardDomain n)) (v : ℝ × Space n) :
    EqOn (forwardD v (w*u)) (w * forwardD v u + u * forwardD v w) (forwardDomain n) := by
  intro z hz
  unfold forwardD
  rw [fderivWithin_mul (forward_unique n z hz)
    (hw.differentiableOn one_ne_zero z hz) (hu.differentiableOn one_ne_zero z hz)]
  rfl

theorem forwardD_mul_vanish (hw : ContDiffOn ℝ 2 w (forwardDomain n))
    (hu : ContDiffOn ℝ 2 u (forwardDomain n)) (hz : z ∈ forwardDomain n)
    (hw₀ : w z = 0) (hu₀ : u z = 0) (hu₁ : ∀ v, forwardD v u z = 0)
    (v v' : ℝ × Space n) :
    forwardD v (forwardD v' (w*u)) z = 0 := by
  have hw' := hw.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hu' := hu.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hdw := forwardD_c1 hw v'
  have hdu := forwardD_c1 hu v'
  rw [forwardD_congr v (forwardD_mul hw' hu' v') hz,
    forwardD_add (w := w * forwardD v' u) (u := u * forwardD v' w)
      (hw'.mul hdu) (hu'.mul hdw) v hz, Pi.add_apply,
    forwardD_mul hw' hdu v hz, forwardD_mul hu' hdw v hz]
  simp only [Pi.add_apply, Pi.mul_apply, hw₀, hu₀, hu₁, zero_mul, mul_zero, add_zero]

theorem barrierPhi_initial (a : ℝ) (hb : 0 < b) (hbR : b < R) (x : Space n) :
    barrierPhi a R b (0,x) = 0 ∧
    (∀ v, forwardD v (barrierPhi a R b) (0,x) = 0) ∧
    (∀ v v', forwardD v (forwardD v' (barrierPhi a R b)) (0,x) = 0) := by
  let w : ℝ × Space n → ℝ := Prod.fst
  let u : ℝ × Space n → ℝ := barrierPsi a R b
  have he : barrierPhi (n := n) a R b = w * (w * u) := by
    funext z
    simp only [barrierPhi_eq, Pi.mul_apply, w, u, pow_two, mul_assoc]
  have hz : (0,x) ∈ forwardDomain n := (le_rfl : (0:ℝ) ≤ 0)
  have hw : ContDiffOn ℝ 2 w (forwardDomain n) := contDiff_fst.contDiffOn
  have hu : ContDiffOn ℝ 2 u (forwardDomain n) := (barrierPsi_smooth a hb hbR).of_le (by simp)
  have hw' := hw.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hu' := hu.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have h₀ : w (0,x) = 0 := rfl
  have h₁ : u (0,x) = 0 := by simp [u,barrierPsi]
  have h₂ : (w*u) (0,x) = 0 := by simp only [Pi.mul_apply,h₀,zero_mul]
  have h₃ (v) : forwardD v (w*u) (0,x) = 0 := by
    rw [forwardD_mul hw' hu' v hz]
    simp only [Pi.add_apply, Pi.mul_apply, h₀, h₁, zero_mul, add_zero]
  rw [he]
  refine ⟨?_, ?_, forwardD_mul_vanish hw (hw.mul hu) hz h₀ h₂ h₃⟩
  · simp only [Pi.mul_apply, h₀, zero_mul]
  · intro v
    rw [forwardD_mul (u := w*u) hw' (hw'.mul hu') v hz]
    simp only [Pi.add_apply, Pi.mul_apply, h₀, zero_mul, add_zero]

end Strauss.High.Grid
end
