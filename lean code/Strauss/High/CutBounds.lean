module

public import Strauss.High.CutIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The wave operator of the cutoff profile is bounded and dominates three halves of the weight. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p a m₀ R b y r s t χ d : ℝ}
variable {x : Space n} {z : ℝ × Space n}

theorem barrierPhi_wave_lower (hn : 11 ≤ n) (ha : 0 < a) (ham : a < m n)
    (hb : 0 < b) (hbR : b < R) (ht : 0 ≤ t) (x : Space n) :
    3/2 * barrierPsi a R b (t,x) ≤ forwardWave (barrierPhi a R b) (t,x) := by
  have hR := hb.trans hbR
  have hf := barrierF_pos (z := (t,x)) a hR ht
  have hc : 0 ≤ coneCut R b (t,x) := smoothCut_nonneg _ _ _
  have h₁ := (barePhi_wave_bounds hn ha ham hR ht x).1
  have hd := smoothCut_slope (neg_lt_neg hbR) (t-‖x‖)
  have h₂ := (slope_cutBracket_bounds ha ham hb hbR ht hd le_rfl).1
  rw [barrierPhi_wave_eq a hb hbR ht]
  calc
    _ = coneCut R b (t,x) * (t*barrierF a R (t,x)*(3/2)) := by
      simp only [barrierPsi]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h₁ hc).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) h₂))

theorem barrierPhi_wave_upper (hn : 11 ≤ n) (ha : 0 < a) (ham : a < m n)
    (hb : 0 < b) (hbR : b < R) (ht : 0 ≤ t) (x : Space n)
    {D : ℝ} (hD : 0 ≤ D) (hd : ∀ y, deriv (smoothCut (-R) (-b)) y ≤ D) :
    forwardWave (barrierPhi a R b) (t,x) ≤
      (6+(a+3)*(2*m n+a+5)+2*(D*(3+m n))) * ((t+t^2)*barrierF a R (t,x)) := by
  have hm := ha.trans ham
  have hR := hb.trans hbR
  have hf := barrierF_pos (z := (t,x)) a hR ht
  have hc : 0 ≤ coneCut R b (t,x) := smoothCut_nonneg _ _ _
  have hc' : coneCut R b (t,x) ≤ 1 := smoothCut_le_one (neg_lt_neg hbR) _
  have h₁ := (barePhi_wave_bounds hn ha ham hR ht x).2
  have h₂ := (slope_cutBracket_bounds ha ham hb hbR ht hD (hd (t-‖x‖))).2
  rw [barrierPhi_wave_eq a hb hbR ht]
  calc
    _ ≤ t*barrierF a R (t,x)*(6+(a+3)*(2*m n+a+5)) +
        2*(t^2*barrierF a R (t,x)) * (D*(3+m n)) :=
      add_le_add ((mul_le_mul_of_nonneg_left h₁ hc).trans
        (mul_le_of_le_one_left (by positivity) hc')) (mul_le_mul_of_nonneg_left h₂ (by positivity))
    _ ≤ _ := by
      have h₃ : 0 ≤ t^2*barrierF a R (t,x)*(6+(a+3)*(2*m n+a+5)) := by positivity
      have h₄ : 0 ≤ 2*(t*barrierF a R (t,x))*(D*(3+m n)) := by positivity
      linarith only [h₃, h₄]

theorem barrierPhi_wave_bounded (hn : 11 ≤ n) (ha : 0 < a) (ham : a < m n)
    (hb : 0 < b) (hbR : b < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ≥ 0, ∀ x : Space n,
      |forwardWave (barrierPhi a R b) (t,x)| ≤ C := by
  obtain ⟨D,hD,hd⟩ := smoothCut_slope_bound (neg_lt_neg hbR)
  have hm := ha.trans ham
  let K := 6+(a+3)*(2*m n+a+5)+2*(D*(3+m n))
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K*2, by positivity, ?_⟩
  intro t ht x
  have hz : (t,x) ∈ forwardDomain n := ht
  have hR := hb.trans hbR
  have hp := (barrierPsi_bounds ha hb hbR hz).1
  have hpos := (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/2) hp).trans
    (barrierPhi_wave_lower hn ha ham hb hbR ht x)
  rw [abs_of_nonneg hpos]
  apply (barrierPhi_wave_upper hn ha ham hb hbR ht x hD hd).trans
  apply mul_le_mul_of_nonneg_left _ hK.le
  have hu := time_mul_barrierF_one ha hR hz (show 1 ≤ 3 by decide)
  have hv := time_mul_barrierF_one ha hR hz (show 2 ≤ 3 by decide)
  rw [pow_one] at hu
  rw [add_mul]
  exact (add_le_add hu hv).trans_eq (by norm_num)

end Strauss.High.Grid
end
