module

public import Strauss.High.BasePower
public import Strauss.High.Subbarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparison of the two time bounds with the lower bound for Ψ on the cone. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {a b p r R t T ε m₀ : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}

theorem error_short {A c d ψ : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hc : 0 < c)
    (ht : t ∈ Icc (0:ℝ) 1) (he : |d| ≤ A*t) (hψ : c*t*(1+t)^(-a-3) ≤ ψ) :
    |d| ≤ A/(c*2^(-a-3))*ψ := by
  have ht₀ := ht.1
  have hr : (2:ℝ)^(-a-3) ≤ (1+t)^(-a-3) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [ht.2]) (by linarith)
  have hlow : (c*2^(-a-3))*t ≤ ψ := by
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans hψ
  refine he.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hlow (by positivity :
    0 ≤ A/(c*2^(-a-3)))))
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]

theorem error_long {B c d ψ : ℝ} (hB : 0 ≤ B) (hc : 0 < c)
    (ht : 1 ≤ t) (he : |d| ≤ B*(1+t)^(-a-2)) (hψ : c*t*(1+t)^(-a-3) ≤ ψ) :
    |d| ≤ (2*B/c)*ψ := by
  have ht₁ : 0 < 1+t := by linarith
  refine he.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hψ (by positivity : 0 ≤ 2*B/c)))
  rw [show -a-2 = -a-3+1 by ring, Real.rpow_add ht₁, Real.rpow_one,
    ← mul_assoc, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ hc.ne']
  calc
    _ = B*(1+t)*(1+t)^(-a-3) := by ring
    _ ≤ B*(2*t)*(1+t)^(-a-3) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hB) (by positivity)
    _ = _ := by ring

theorem comparison_to_barrier (E : ℝ → ℝ × Space n → ℝ)
    (ha : 0 < a) (hb : 0 < b) (hbR : b < R)
    (hout : ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ≥ 0, ∀ x : Space n, t+b < ‖x‖ → E ε (t,x) = 0)
    (hshort : ∃ A : ℝ, 0 ≤ A ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      ∀ x : Space n, |E ε (t,x)| ≤ A*t)
    (hlong : ∃ B : ℝ, 0 ≤ B ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ≥ 1,
      ∀ x : Space n, |E ε (t,x)| ≤ B*(1+t)^(-a-2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ≥ 0, ∀ x : Space n,
      |E ε (t,x)| ≤ C*barrierPsi a R b (t,x) := by
  obtain ⟨A,hA,h₁⟩ := hshort
  obtain ⟨B,hB,h₂⟩ := hlong
  obtain ⟨c,hc,hl⟩ := barrier_lower_both n ha (hb.trans hbR) hbR
  refine ⟨max (A/(c*2^(-a-3))) (2*B/c), by positivity, ?_⟩
  intro ε hε t ht x
  have hψ := (barrierPsi_bounds ha hb hbR (z := (t,x)) ht).1
  by_cases hx : t+b < ‖x‖
  · rw [hout ε hε t ht x hx, abs_zero]
    exact mul_nonneg (by positivity) hψ
  have hlow := (hl t ht x (not_lt.mp hx)).1
  rcases le_total t 1 with ht₁ | ht₁
  · exact (error_short ha hA hc ⟨ht,ht₁⟩ (h₁ ε hε t ⟨ht,ht₁⟩ x) hlow).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hψ)
  · exact (error_long hB hc ht₁ (h₂ ε hε t ht₁ x) hlow).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hψ)

/-- The base error estimate in Section 3.2(2), given the free wave bounds. -/
theorem base_error (hn : 11 ≤ n) (hp : pConf n (by omega) < p) (hb : 0 < b) (hbR : b < R)
    (hV : ContDiffOn ℝ 1 V (forwardDomain n))
    (hs : ∀ t ≥ 0, ∀ x, t+b < ‖x‖ → V (t,x) = 0)
    (hf : ∀ x, V (0,x) = f x) (hdec : ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ < m n → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ∀ x : Space n,
      |V (t,x)| ≤ C*(1+t+‖x‖)^(-m n)*(1+|t-‖x‖|)^(-ℓ)) :
    let a := alpha p (one_lt_of_pConf_lt hp)
    let k := jetAdjust (fun y => |f y|^p)
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ≥ 0, ∀ x : Space n,
      |baseWave V f p ε (t,x)| ≤ A*(1+t)^(-a) ∧
      |forwardWave k (t,x) - |baseWave V f p ε (t,x)|^p| ≤ C*barrierPsi a R b (t,x) := by
  intro a k
  have hp₁ := one_lt_of_pConf_lt hp
  have hp₀ : 0 < p := by linarith
  have ha : 0 < a := div_pos zero_lt_two (sub_pos.mpr hp₁)
  have ham : a < m n := (pConf_lt_iff_alpha_lt_m (n := n) (by omega) hp₁).mp hp
  have hfex : ∀ y, b < ‖y‖ → f y = 0 := by
    intro y hy
    rw [← hf]
    exact hs 0 le_rfl y (by simpa only [zero_add] using hy)
  obtain ⟨A,hA,hu⟩ := baseWave_decay hn hp₁ ham hfex hdec
  let E := fun (ε : ℝ) (z : ℝ × Space n) => forwardWave k z - |baseWave V f p ε z|^p
  have hout : ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ≥ 0, ∀ x : Space n, t+b < ‖x‖ → E ε (t,x) = 0 := by
    intro ε _ t ht x hx
    obtain ⟨hv,hk⟩ := baseWave_outside hp₁ hfex hs ht hx ε
    dsimp only [E, k]
    rw [hv, hk, abs_zero, Real.zero_rpow hp₀.ne', sub_zero]
  obtain ⟨C,hC,h⟩ := comparison_to_barrier E ha hb hbR hout
    (base_short_error hp₁ ha hV hs hf hA hu) (base_long_error hp₁ hfex hA hu)
  exact ⟨A,C,hA,hC,fun ε hε t ht x => ⟨hu ε hε t ht x,h ε hε t ht x⟩⟩

end Strauss.High.Grid
end
