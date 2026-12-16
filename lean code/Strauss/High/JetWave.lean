module

public import Strauss.High.JetSecondTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The initial value and uniform first-order error of the wave operator. -/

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

theorem jetAdjust_wave_initial (hG : LipschitzWith L G) (x : Space n) :
    forwardWave (jetAdjust G) (0,x) = G x := by
  simp [forwardWave, jetAdjust_initialDD hG]

theorem jetAdjust_closed_error (hG : LipschitzWith L G) (v w : ℝ × Space n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x : Space n,
      |forwardD w (forwardD v (jetAdjust G)) (t,x) - v.1 * w.1 * G x| ≤ C*t := by
  obtain ⟨C, hC, he⟩ := jetAdjust_second_error hG v w
  refine ⟨C, hC, ?_⟩
  intro t ht x
  have hc : closure (Ioo (0:ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one
  have hf : ContinuousOn (fun s => forwardD w (forwardD v (jetAdjust G)) (s,x))
      (closure (Ioo (0:ℝ) 1)) := by
    rw [hc]
    exact (jetAdjust_continuousDD hG v w).comp
      (continuousOn_id.prodMk continuousOn_const) (fun _ hs => hs.1)
  refine le_on_closure (s := Ioo (0:ℝ) 1)
    (f := fun s => |forwardD w (forwardD v (jetAdjust G)) (s,x) - v.1 * w.1 * G x|)
    (g := fun s => C*s) ?_ (hf.sub continuousOn_const).abs
    (continuousOn_const.mul continuousOn_id) (hc.symm ▸ ht)
  intro s hs
  rw [mul_comm C]
  exact he (s,x) hs.1 hs.2

theorem jetAdjust_wave_error (hG : LipschitzWith L G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x : Space n,
      |forwardWave (jetAdjust G) (t,x) - G x| ≤ C*t := by
  let e (i : Fin n) : ℝ × Space n := (0,EuclideanSpace.single i 1)
  obtain ⟨C, hC, htime⟩ := jetAdjust_closed_error hG (1,0) (1,0)
  choose D hD hspace using fun i : Fin n => jetAdjust_closed_error hG (e i) (e i)
  refine ⟨C + ∑ i, D i, add_nonneg hC (Finset.sum_nonneg fun i _ => hD i), ?_⟩
  intro t ht x
  let H (i : Fin n) := forwardD (e i) (forwardD (e i) (jetAdjust G)) (t,x)
  have hsum : |∑ i, H i| ≤ (∑ i, D i)*t := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs H _).trans (Finset.sum_le_sum fun i _ => ?_)
    simpa [H,e] using hspace i t ht x
  have hd : |forwardD (1,0) (forwardD (1,0) (jetAdjust G)) (t,x) - G x| ≤ C*t := by
    simpa using htime t ht x
  rw [forwardWave, sub_right_comm, add_mul, sub_eq_add_neg _ (∑ i, H i)]
  exact (abs_add_le _ _).trans (add_le_add hd (by rwa [abs_neg]))

end Strauss.High.Grid
end
