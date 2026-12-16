module

public import Strauss.High.LogWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The maximum of the weight on a closed cylinder and the factor two comparison. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {a b p t s L R T σ τ w A B : ℝ}
variable {x y : Space n} {z z' : ℝ × Space n} {i : Index n}


theorem weight_mesh (n : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 ≤ R) (hRL : R ≤ L)
    (hL : L ≤ Real.log 2 / (1 + 3*b + a*Real.sqrt n)) :
    3*b*L + a*Real.sqrt n*R ≤ Real.log 2 := by
  have h₁ := (le_div_iff₀ (by positivity)).mp hL
  have h₂ := mul_le_mul_of_nonneg_left hRL (by positivity : 0 ≤ a * Real.sqrt n)
  linarith

def cylinderPeak (a b L R : ℝ) (i : Index n) : ℝ :=
  sSup (weight a b '' cylinder L R i)

theorem cylinderPeak_max (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hne : (cylinder L R i).Nonempty) (ht : ∀ z ∈ cylinder L R i, 0 ≤ z.1) :
    cylinderPeak a b L R i ∈ Ioc (0:ℝ) 1 ∧
      (∃ z ∈ cylinder L R i, weight a b z = cylinderPeak a b L R i) ∧
      ∀ z ∈ cylinder L R i, weight a b z ≤ cylinderPeak a b L R i := by
  have hw := isWeight_weight n ha hb
  have hc := hw.1.mono (show cylinder L R i ⊆ time ×ˢ univ from
    fun z hz => ⟨ht z hz,mem_univ _⟩)
  obtain ⟨w,hw'⟩ := ((cylinder_compact L R i).image_of_continuousOn hc).exists_isGreatest
    (hne.image _)
  rw [show cylinderPeak a b L R i = w from hw'.csSup_eq]
  obtain ⟨z,hz,rfl⟩ := hw'.1
  exact ⟨hw.2 z (ht z hz), ⟨z,hz,rfl⟩, fun y hy => hw'.2 ⟨y,hy,rfl⟩⟩

theorem cylinder_weight_bounds (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 ≤ R)
    (hne : (cylinder L R i).Nonempty) (ht : ∀ z ∈ cylinder L R i, 0 ≤ z.1)
    (hsmall : 3*b*L + a*Real.sqrt n*R ≤ Real.log 2) :
    let w := cylinderPeak a b L R i
    w ∈ Ioc (0:ℝ) 1 ∧ ∀ z ∈ cylinder L R i, w/2 ≤ weight a b z ∧ weight a b z ≤ w := by
  intro w
  obtain ⟨hw,⟨y,hy,he⟩,hub⟩ := cylinderPeak_max ha hb hne ht
  refine ⟨hw, fun z hz => ⟨?_,hub z hz⟩⟩
  have h := (le_abs_self _).trans ((log_weight_cylinder ha hb hR (ht y hy) (ht z hz) hy hz).trans hsmall)
  change weight a b y = w at he
  rw [he] at h
  have hw₀ : 0 < w := hw.1
  have hz₀ := ((isWeight_weight n ha hb).2 z (ht z hz)).1
  apply (Real.log_le_log_iff (by positivity) hz₀).mp
  rw [Real.log_div hw₀.ne' two_ne_zero]
  linarith

end Strauss.High.Grid
end
