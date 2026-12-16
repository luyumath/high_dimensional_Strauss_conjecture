module

public import Strauss.High.WeightedStartWave
public import Strauss.High.StartTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The support, traces and vanishing initial excess of the weighted supersolution. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {a b p r R t s ε α : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}
variable {Φ Ψ W w : ℝ × Space n → ℝ} {A B C D : ℝ}

theorem weightedStart_cone (a b : ℝ) (hp : 1 < p) (hrR : r < R)
    (hs : ∀ t ≥ 0, ∀ x, t+r < ‖x‖ → V (t,x) = 0) (hf : ∀ x, V (0,x) = f x)
    (α B ε : ℝ) :
    let k := jetAdjust (weightedDatum a b p f)
    let Φ := barrierPhi (n := n) α R r
    ∀ t ≥ 0, ∀ x, t+R < ‖x‖ → startWave V k Φ p B ε (t,x) = 0 := by
  intro k Φ t ht x hx
  have hx' : t+r < ‖x‖ := (add_lt_add_right hrR t).trans hx
  have hk : k (t,x) = 0 :=
    jetAdjust_outside (weightedDatum_outside hp (exterior_data hs hf)) ht (.inr hx')
  have hΦ : Φ (t,x) = 0 := by
    unfold Φ barrierPhi
    rw [coneCut_zero (z := (t,x)) r hx.le, zero_mul]
  rw [startWave_apply, hs t ht x hx', hk, hΦ, mul_zero, mul_zero, add_zero, mul_zero, add_zero]

theorem weightedStart_initial (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 < p) (he : 0 ≤ ε) (hr : 0 < r) (hrR : r < R)
    (hV : ContDiffOn ℝ 2 V (forwardDomain n))
    (hzero : ∀ t ≥ 0, ∀ x, forwardWave V (t,x) = 0)
    (hs : ∀ t ≥ 0, ∀ x, t+r < ‖x‖ → V (t,x) = 0) (hf : ∀ x, V (0,x) = f x)
    (hg : ∀ x, derivWithin (fun t => V (t,x)) time 0 = g x) (α B : ℝ) :
    let k := jetAdjust (weightedDatum a b p f)
    let Φ := barrierPhi (n := n) α R r
    let w := startWave V k Φ p B ε
    ContDiffOn ℝ 2 w (forwardDomain n) ∧
    (∀ x, w (0,x) = ε * f x) ∧
    (∀ x, derivWithin (fun t => w (t,x)) time 0 = ε * g x) ∧
    (∀ x, weightedExcess p (weight a b) w (0,x) = 0) := by
  intro k Φ w
  obtain ⟨hk,_,hk₀,_,hk₁,_,hkw,_⟩ := weighted_adjustment ha hb hp (exterior_data hs hf)
  have hΦ : ContDiffOn ℝ 2 Φ (forwardDomain n) :=
    (barrierPhi_smooth α hr hrR).of_le (by simp)
  have hw : ContDiffOn ℝ 2 w (forwardDomain n) := startWave_c2 hV hk hΦ
  have hw₀ (x : Space n) : w (0,x) = ε*f x := by
    have hφ : Φ (0,x) = 0 := (barrierPhi_initial α hr hrR x).1
    simp only [w,k,startWave_apply,hf,hk₀,hφ,mul_zero,add_zero]
  refine ⟨hw,hw₀,?_,?_⟩
  · intro x
    have hv := hV.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have hφ : forwardD (1,0) Φ (0,x) = 0 := (barrierPhi_initial α hr hrR x).2.1 _
    rw [← forwardD_initial (hw.of_le (by norm_num)) x]
    unfold w k
    rw [startWave_derivative hv (hk.of_le (by norm_num)) (hΦ.of_le (by norm_num)) _
        (z := (0,x)) (show (0:ℝ) ≤ 0 from le_rfl),
      forwardD_initial hv x, hg, hk₁, hφ, mul_zero, add_zero, mul_zero, add_zero]
  · intro x
    have hφ : forwardWave Φ (0,x) = 0 := by
      unfold Φ
      simp [forwardWave, (barrierPhi_initial α hr hrR x).2.2]
    rw [weightedExcess, hw₀, abs_mul, abs_of_nonneg he, Real.mul_rpow he (abs_nonneg _)]
    unfold w k
    rw [startWave_operator hV hk hΦ (z := (0,x)) (show (0:ℝ) ≤ 0 from le_rfl)
      (hzero 0 le_rfl x), hkw, weightedDatum, hφ, mul_zero, add_zero,
      mul_left_comm (weight a b (0,x)) (ε^p), sub_self]

end Strauss.High.Grid
end
