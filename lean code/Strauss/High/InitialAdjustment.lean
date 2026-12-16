module

public import Strauss.High.JetSupport
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The initial correction for a Lipschitz function and for the power of the given datum. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {t r R b p : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {G : Space n → ℝ}
variable {u : ℝ × Space n → ℝ} {v w : ℝ × Space n}
open scoped NNReal
variable {L : ℝ≥0}

theorem jet (hG : LipschitzWith L G) (hn : ∀ x, 0 ≤ G x)
    (hs : ∀ y, b < ‖y‖ → G y = 0) :
    let k := jetAdjust G
    ContDiffOn ℝ 2 k (forwardDomain n) ∧
    (∀ z, 0 ≤ k z) ∧
    (∀ x, k (0,x) = 0) ∧
    (∀ x, derivWithin (fun t => k (t,x)) time 0 = 0) ∧
    (∀ x v, forwardD v k (0,x) = 0) ∧
    (∀ x v w, forwardD w (forwardD v k) (0,x) = v.1 * w.1 * G x) ∧
    (∀ x, forwardWave k (0,x) = G x) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x, |forwardWave k (t,x) - G x| ≤ C*t) ∧
    tsupport ((forwardDomain n).indicator (forwardWave k)) ⊆
        tsupport ((forwardDomain n).indicator k) ∧
    tsupport ((forwardDomain n).indicator k) ⊆
        {z : ℝ × Space n | z.1 ∈ Icc (0:ℝ) 2 ∧ ‖z.2‖ ≤ z.1 + b} := by
  have hc := jetAdjust_c2 hG
  exact ⟨hc, jetAdjust_nonneg hn, jetAdjust_initial G,
    fun x => (forwardD_initial (hc.of_le (by norm_num)) x).symm.trans
      (jetAdjust_initialD hG x _),
    jetAdjust_initialD hG, jetAdjust_initialDD hG, jetAdjust_wave_initial hG,
    jetAdjust_wave_error hG, forwardWave_support _, jetAdjust_support hs⟩

theorem datum_power_lipschitz (hp : 1 < p) (f : SpatialTest n) :
    ∃ L : ℝ≥0, LipschitzWith L (fun y => |f y| ^ p) := by
  have h₁ : ContDiff ℝ 1 (fun x => |f x| ^ p) := by
    simpa only [Real.norm_eq_abs] using (f.contDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).norm_rpow hp
  have hc : HasCompactSupport (fun x => |f x| ^ p) :=
    f.hasCompactSupport.comp_left (g := fun y : ℝ => |y| ^ p)
      (by simp [Real.zero_rpow (show p ≠ 0 by linarith)])
  exact h₁.lipschitzWith_of_hasCompactSupport hc one_ne_zero

theorem initial_adjustment (hp : 1 < p) (f : SpatialTest n)
    (hs : ∀ y, b < ‖y‖ → f y = 0) :
    let k := jetAdjust (fun y => |f y| ^ p)
    ContDiffOn ℝ 2 k (forwardDomain n) ∧
    (∀ z, 0 ≤ k z) ∧
    (∀ x, k (0,x) = 0) ∧
    (∀ x, derivWithin (fun t => k (t,x)) time 0 = 0) ∧
    (∀ x v, forwardD v k (0,x) = 0) ∧
    (∀ x v w, forwardD w (forwardD v k) (0,x) = v.1 * w.1 * |f x|^p) ∧
    (∀ x, forwardWave k (0,x) = |f x|^p) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x, |forwardWave k (t,x) - |f x|^p| ≤ C*t) ∧
    tsupport ((forwardDomain n).indicator (forwardWave k)) ⊆
        tsupport ((forwardDomain n).indicator k) ∧
    tsupport ((forwardDomain n).indicator k) ⊆
        {z : ℝ × Space n | z.1 ∈ Icc (0:ℝ) 2 ∧ ‖z.2‖ ≤ z.1 + b} := by
  obtain ⟨L, hL⟩ := datum_power_lipschitz hp f
  exact jet hL (fun x => Real.rpow_nonneg (abs_nonneg _) _) (fun y hy => by
    simp [hs y hy, Real.zero_rpow (show p ≠ 0 by linarith)])

end Strauss.High.Grid
end
