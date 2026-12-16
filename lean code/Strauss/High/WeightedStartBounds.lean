module

public import Strauss.High.WeightedStartWave
public import Strauss.High.StartBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Lower and upper bounds for the initial weighted excess. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {a b p r R t s ε α : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}
variable {Φ Ψ W w : ℝ × Space n → ℝ} {A B C D : ℝ}

theorem weightedStart_lower (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 11 ≤ n) (hp : pConf n (by omega) < p)
    (hr : 0 < r) (hrR : r < R)
    (hV : ContDiffOn ℝ 2 V (forwardDomain n))
    (hzero : ∀ t ≥ 0, ∀ x, forwardWave V (t,x) = 0)
    (hs : ∀ t ≥ 0, ∀ x, t+r < ‖x‖ → V (t,x) = 0)
    (hf : ∀ x, V (0,x) = f x)
    (hdec : ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ < m n → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ∀ x : Space n,
      |V (t,x)| ≤ C*(1+t+‖x‖)^(-m n)*(1+|t-‖x‖|)^(-ℓ)) :
    let α := alpha p (one_lt_of_pConf_lt hp)
    let k := jetAdjust (weightedDatum a b p f)
    let Φ := barrierPhi (n := n) α R r
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧ ∀ ε ∈ Ioo (0:ℝ) δ, ∀ t ≥ 0, ∀ x : Space n,
      ε^p * barrierPsi α R r (t,x) ≤ weightedExcess p (weight a b) (startWave V k Φ p B ε) (t,x) := by
  intro α k Φ
  have hp₁ := one_lt_of_pConf_lt hp
  have hα : 0 < α := div_pos zero_lt_two (sub_pos.mpr hp₁)
  have ham : α < m n := (pConf_lt_iff_alpha_lt_m (n := n) (by omega) hp₁).mp hp
  have hk : ContDiffOn ℝ 2 k (forwardDomain n) :=
    (weighted_adjustment ha hb hp₁ (exterior_data hs hf)).1
  have hΦ : ContDiffOn ℝ 2 Φ (forwardDomain n) :=
    (barrierPhi_smooth α hr hrR).of_le (by simp)
  obtain ⟨A,D,hA,hD,hu⟩ := weighted_base_error ha hb hn hp hr hrR (hV.of_le (by norm_num)) hs hf hdec
  obtain ⟨C,hC,hi⟩ := weighted_barrier_increment (V := V) (f := f) ha hb hp₁ hr hrR hA
    (fun ε hε t ht x => (hu ε hε t ht x).1)
  obtain ⟨B,hB,hbig⟩ := start_coefficient hD
  let δ := min 1 ((2*C*B)^((-1:ℝ)/(p-1)))
  obtain ⟨hδ,hsmall⟩ := start_threshold hp₁ hC hB
  refine ⟨B,δ,hB,hδ,?_⟩
  intro ε hε t ht x
  obtain ⟨he,hβ,_,_,hsize⟩ := hsmall ε hε
  have hψ := (barrierPsi_bounds hα hr hrR (z := (t,x)) ht).1
  have hinc := (hi ε he _ hβ.le t ht x).trans (mul_le_of_le_one_left hψ hsize)
  have hl := barrierPhi_wave_lower hn hα ham hr hrR ht x
  have he₀ : 0 ≤ ε := hε.1.le
  rw [weightedStart_excess hp₁ he₀ hV hk hΦ (z := (t,x)) ht (hzero t ht x)]
  exact mul_le_mul_of_nonneg_left
    (barrier_error_sign hB hbig hψ hl (hu ε he t ht x).2 hinc) (Real.rpow_nonneg he₀ p)

theorem weightedStart_upper (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 11 ≤ n) (hp : pConf n (by omega) < p)
    (hr : 0 < r) (hrR : r < R)
    (hV : ContDiffOn ℝ 2 V (forwardDomain n))
    (hzero : ∀ t ≥ 0, ∀ x, forwardWave V (t,x) = 0)
    (hs : ∀ t ≥ 0, ∀ x, t+r < ‖x‖ → V (t,x) = 0)
    (hf : ∀ x, V (0,x) = f x) (hB : 0 < B) :
    let α := alpha p (one_lt_of_pConf_lt hp)
    let k := jetAdjust (weightedDatum a b p f)
    let Φ := barrierPhi (n := n) α R r
    ∃ D : ℝ, 0 < D ∧ ∀ ε ≥ 0, ∀ t ≥ 0, ∀ x : Space n,
      weightedExcess p (weight a b) (startWave V k Φ p B ε) (t,x) ≤ D * ε^p := by
  intro α k Φ
  have hp₁ := one_lt_of_pConf_lt hp
  have hα : 0 < α := div_pos zero_lt_two (sub_pos.mpr hp₁)
  have ham : α < m n := (pConf_lt_iff_alpha_lt_m (n := n) (by omega) hp₁).mp hp
  have hext := exterior_data hs hf
  have hk : ContDiffOn ℝ 2 k (forwardDomain n) := (weighted_adjustment ha hb hp₁ hext).1
  have hΦ : ContDiffOn ℝ 2 Φ (forwardDomain n) :=
    (barrierPhi_smooth α hr hrR).of_le (by simp)
  obtain ⟨_,D,_,hD,hk'⟩ := weighted_adjustment_decay ha hb hp₁ hext α
  obtain ⟨C,hC,hc⟩ := barrierPhi_wave_bounded hn hα ham hr hrR
  refine ⟨D+B*C, by positivity, ?_⟩
  intro ε he t ht x
  have hd : forwardWave k (t,x) ≤ D :=
    (le_abs_self _).trans (((hk' t ht x).2).trans
      (mul_le_of_le_one_right hD (Real.rpow_le_one_of_one_le_of_nonpos
        (le_add_of_nonneg_right ht) (by linarith))))
  have hc' : forwardWave Φ (t,x) ≤ C := (le_abs_self _).trans (hc t ht x)
  have hw := (isWeight_weight n ha hb).2 (t,x) ht
  unfold weightedExcess
  refine (sub_le_self _ (mul_nonneg hw.1.le (Real.rpow_nonneg (abs_nonneg _) _))).trans ?_
  rw [startWave_operator hV hk hΦ (z := (t,x)) ht (hzero t ht x), mul_comm (D+B*C)]
  exact mul_le_mul_of_nonneg_left (add_le_add hd (mul_le_mul_of_nonneg_left hc' hB.le))
    (Real.rpow_nonneg he _)

theorem weighted_excess_on_cone (hα : 0 < α) (hr : 0 < r) (hrR : r < R) (he : 0 < ε)
    (hl : ∀ t ≥ 0, ∀ x : Space n,
      ε^p*barrierPsi α R r (t,x) ≤ weightedExcess p (weight a b) u (t,x)) :
    (∀ t ≥ 0, ∀ x, 0 ≤ weightedExcess p (weight a b) u (t,x)) ∧
    (∀ t > 0, ∀ x : Space n, ‖x‖ < t+r → 0 < weightedExcess p (weight a b) u (t,x)) := by
  obtain ⟨c,hc,h⟩ := barrier_lower_both n hα (hr.trans hrR) hrR
  have he' := Real.rpow_pos_of_pos he p
  refine ⟨fun t ht x => le_trans (mul_nonneg he'.le
    (barrierPsi_bounds hα hr hrR (z := (t,x)) ht).1) (hl t ht x), ?_⟩
  intro t ht x hx
  have hp : 0 < barrierPsi α R r (t,x) := lt_of_lt_of_le (by positivity) (h t ht.le x hx.le).1
  exact (mul_pos he' hp).trans_le (hl t ht.le x)

end Strauss.High.Grid
end
