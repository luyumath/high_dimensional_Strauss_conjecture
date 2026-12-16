module

public import Strauss.High.WeightedBaseError
public import Strauss.High.WeightedExcess
public import Strauss.High.StartWave
public import Strauss.High.BarrierIncrement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact weighted excess and the contribution of the barrier. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {a b p r R t s ε α : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}
variable {Φ Ψ W w : ℝ × Space n → ℝ} {A B C D : ℝ}

theorem weightedStart_factor (hp : 1 < p) (hε : 0 ≤ ε) (z : ℝ × Space n) :
    startWave V (jetAdjust (weightedDatum a b p f)) Φ p B ε z =
      ε*(weightedBase a b V f p ε z + B*ε^(p-1)*Φ z) := by
  rw [startWave_apply, cutoff_pow_split hε hp, weightedBase]
  ring

theorem weightedStart_excess (hp : 1 < p) (hε : 0 ≤ ε)
    (hV : ContDiffOn ℝ 2 V (forwardDomain n))
    (hk : ContDiffOn ℝ 2 (jetAdjust (weightedDatum a b p f)) (forwardDomain n))
    (hΦ : ContDiffOn ℝ 2 Φ (forwardDomain n)) (hz : z ∈ forwardDomain n)
    (hzero : forwardWave V z = 0) :
    let k := jetAdjust (weightedDatum a b p f)
    weightedExcess p (weight a b) (startWave V k Φ p B ε) z =
      ε^p*(forwardWave k z + B*forwardWave Φ z -
        weight a b z * |weightedBase a b V f p ε z + B*ε^(p-1)*Φ z|^p) := by
  dsimp only
  rw [weightedExcess, startWave_operator hV hk hΦ hz hzero, weightedStart_factor hp hε, abs_mul,
    abs_of_nonneg hε, Real.mul_rpow hε (abs_nonneg _), mul_sub, mul_left_comm (weight a b z) (ε^p)]

theorem weighted_barrier_increment (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 < p) (hr : 0 < r) (hrR : r < R) {A : ℝ} (hA : 0 ≤ A)
    (hu : ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ≥ 0, ∀ x : Space n,
      |weightedBase a b V f p ε (t,x)| ≤ A*(1+t)^(-alpha p hp)) :
    let α := alpha p hp
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ β ≥ 0, ∀ t ≥ 0, ∀ x : Space n,
      |weight a b (t,x) * (|weightedBase a b V f p ε (t,x) + β*barrierPhi α R r (t,x)|^p) -
        weight a b (t,x) * (|weightedBase a b V f p ε (t,x)|^p)| ≤ C*(β+β^p)*barrierPsi α R r (t,x) := by
  intro α
  have hα : 0 < α := div_pos zero_lt_two (sub_pos.mpr hp)
  refine ⟨max 1 (p*3^(p-1)*(A^(p-1)+1)), le_max_left _ _, ?_⟩
  intro ε hε β hβ t ht x
  have hψ := (barrierPsi_bounds hα hr hrR (z := (t,x)) ht).1
  have hφ := (barrierPhi_bounds hα hr hrR (z := (t,x)) ht).1
  have hw := (isWeight_weight n ha hb).2 (t,x) ht
  rw [← mul_sub, abs_mul, abs_of_pos hw.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) hw.2).trans ?_
  exact (increment_times_barrier hp hA ht hψ hφ hβ (barrierPhi_eq α R r (t,x))
    (barrierPhi_power_le hp hr hrR ht) (hu ε hε t ht x)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (by positivity)) hψ)

end Strauss.High.Grid
end
