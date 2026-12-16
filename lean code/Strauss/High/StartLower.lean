module

public import Strauss.High.StartWave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed coefficient and a uniform lower bound for the excess of the initial supersolution. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {a b p r R t T ε m₀ : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}
variable {Φ Ψ : ℝ × Space n → ℝ} {A B C D : ℝ}

theorem exterior_data (hs : ∀ t ≥ 0, ∀ x, t+b < ‖x‖ → V (t,x) = 0)
    (hf : ∀ x, V (0,x) = f x) : ∀ x, b < ‖x‖ → f x = 0 := by
  intro x hx
  rw [← hf]
  exact hs 0 le_rfl x (by rwa [zero_add])

theorem startWave_lower (hn : 11 ≤ n) (hp : pConf n (by omega) < p)
    (hb : 0 < b) (hbR : b < R)
    (hV : ContDiffOn ℝ 2 V (forwardDomain n))
    (hzero : ∀ t ≥ 0, ∀ x, forwardWave V (t,x) = 0)
    (hs : ∀ t ≥ 0, ∀ x, t+b < ‖x‖ → V (t,x) = 0)
    (hf : ∀ x, V (0,x) = f x)
    (hdec : ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ < m n → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ∀ x : Space n,
      |V (t,x)| ≤ C*(1+t+‖x‖)^(-m n)*(1+|t-‖x‖|)^(-ℓ)) :
    let a := alpha p (one_lt_of_pConf_lt hp)
    let k := jetAdjust (fun y => |f y|^p)
    let Φ := barrierPhi (n := n) a R b
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧ ∀ ε ∈ Ioo (0:ℝ) δ, ∀ t ≥ 0, ∀ x : Space n,
      ε^p * barrierPsi a R b (t,x) ≤ excess p (startWave V k Φ p B ε) (t,x) := by
  intro a k Φ
  have hp₁ := one_lt_of_pConf_lt hp
  have ha : 0 < a := div_pos zero_lt_two (sub_pos.mpr hp₁)
  have ham : a < m n := (pConf_lt_iff_alpha_lt_m (n := n) (by omega) hp₁).mp hp
  have hk : ContDiffOn ℝ 2 k (forwardDomain n) :=
    (initial_adjustment hp₁ f (exterior_data hs hf)).1
  have hΦ : ContDiffOn ℝ 2 Φ (forwardDomain n) :=
    (barrierPhi_smooth a hb hbR).of_le (by simp)
  obtain ⟨A,D,hA,hD,hu⟩ := base_error hn hp hb hbR (hV.of_le (by norm_num)) hs hf hdec
  obtain ⟨C,hC,hi⟩ := barrier_increment (V := V) (f := f) hp₁ hb hbR hA
    (fun ε hε t ht x => (hu ε hε t ht x).1)
  obtain ⟨B,hB,hbig⟩ := start_coefficient hD
  let δ := min 1 ((2*C*B)^((-1:ℝ)/(p-1)))
  obtain ⟨hδ,hsmall⟩ := start_threshold hp₁ hC hB
  refine ⟨B,δ,hB,hδ,?_⟩
  intro ε hε t ht x
  obtain ⟨he,hβ,_,_,hsize⟩ := hsmall ε hε
  have hψ := (barrierPsi_bounds ha hb hbR (z := (t,x)) ht).1
  have hinc := (hi ε he _ hβ.le t ht x).trans (mul_le_of_le_one_left hψ hsize)
  have hl := barrierPhi_wave_lower hn ha ham hb hbR ht x
  have he₀ : 0 ≤ ε := hε.1.le
  rw [startWave_excess hp₁ he₀ hV hk hΦ (z := (t,x)) ht (hzero t ht x)]
  exact mul_le_mul_of_nonneg_left
    (barrier_error_sign hB hbig hψ hl (hu ε he t ht x).2 hinc) (Real.rpow_nonneg he₀ p)

end Strauss.High.Grid
end
