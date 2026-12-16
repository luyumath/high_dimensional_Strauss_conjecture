module

public import Strauss.High.StartLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Upper bound for the excess and strict positivity on the inner cone. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {a b p r R t T ε m₀ : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}
variable {Φ Ψ : ℝ × Space n → ℝ} {A B C D : ℝ}

theorem startWave_upper (hn : 11 ≤ n) (hp : pConf n (by omega) < p)
    (hb : 0 < b) (hbR : b < R)
    (hV : ContDiffOn ℝ 2 V (forwardDomain n))
    (hzero : ∀ t ≥ 0, ∀ x, forwardWave V (t,x) = 0)
    (hs : ∀ t ≥ 0, ∀ x, t+b < ‖x‖ → V (t,x) = 0)
    (hf : ∀ x, V (0,x) = f x) (hB : 0 < B) :
    let a := alpha p (one_lt_of_pConf_lt hp)
    let k := jetAdjust (fun y => |f y|^p)
    let Φ := barrierPhi (n := n) a R b
    ∃ D : ℝ, 0 < D ∧ ∀ ε ≥ 0, ∀ t ≥ 0, ∀ x : Space n,
      excess p (startWave V k Φ p B ε) (t,x) ≤ D * ε^p := by
  intro a k Φ
  have hp₁ := one_lt_of_pConf_lt hp
  have ha : 0 < a := div_pos zero_lt_two (sub_pos.mpr hp₁)
  have ham : a < m n := (pConf_lt_iff_alpha_lt_m (n := n) (by omega) hp₁).mp hp
  have hext := exterior_data hs hf
  have hk : ContDiffOn ℝ 2 k (forwardDomain n) := (initial_adjustment hp₁ f hext).1
  have hΦ : ContDiffOn ℝ 2 Φ (forwardDomain n) :=
    (barrierPhi_smooth a hb hbR).of_le (by simp)
  obtain ⟨_,D,_,hD,hk'⟩ := adjustment_decay hp₁ hext a
  obtain ⟨C,hC,hc⟩ := barrierPhi_wave_bounded hn ha ham hb hbR
  refine ⟨D+B*C, by positivity, ?_⟩
  intro ε he t ht x
  have hd : forwardWave k (t,x) ≤ D :=
    (le_abs_self _).trans (((hk' t ht x).2).trans
      (mul_le_of_le_one_right hD (Real.rpow_le_one_of_one_le_of_nonpos
        (le_add_of_nonneg_right ht) (by linarith))))
  have hc' : forwardWave Φ (t,x) ≤ C := (le_abs_self _).trans (hc t ht x)
  unfold excess
  refine (sub_le_self _ (Real.rpow_nonneg (abs_nonneg _) _)).trans ?_
  rw [startWave_operator hV hk hΦ (z := (t,x)) ht (hzero t ht x), mul_comm (D+B*C)]
  exact mul_le_mul_of_nonneg_left (add_le_add hd (mul_le_mul_of_nonneg_left hc' hB.le))
    (Real.rpow_nonneg he _)

theorem excess_on_cone (ha : 0 < a) (hb : 0 < b) (hbR : b < R) (he : 0 < ε)
    (hl : ∀ t ≥ 0, ∀ x : Space n,
      ε^p*barrierPsi a R b (t,x) ≤ excess p u (t,x)) :
    (∀ t ≥ 0, ∀ x, 0 ≤ excess p u (t,x)) ∧
    (∀ t > 0, ∀ x : Space n, ‖x‖ < t+b → 0 < excess p u (t,x)) := by
  obtain ⟨c,hc,h⟩ := barrier_lower_both n ha (hb.trans hbR) hbR
  have he' := Real.rpow_pos_of_pos he p
  refine ⟨fun t ht x => le_trans (mul_nonneg he'.le
    (barrierPsi_bounds ha hb hbR (z := (t,x)) ht).1) (hl t ht x), ?_⟩
  intro t ht x hx
  have hp : 0 < barrierPsi a R b (t,x) := lt_of_lt_of_le (by positivity) (h t ht.le x hx.le).1
  exact (mul_pos he' hp).trans_le (hl t ht.le x)

end Strauss.High.Grid
end
