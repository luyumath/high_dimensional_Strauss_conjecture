module

public import Strauss.High.WeightedStartOrder
public import Strauss.High.WeightedStartTrace
public import Strauss.High.WeightedStartBounds
public import Strauss.High.ConeMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The initial weighted supersolution in Section 6, step (1). -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {a b p r R t s ε α : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}
variable {Φ Ψ W w : ℝ × Space n → ℝ} {A B C D : ℝ}

theorem initialWeightedSupersolution (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 11 ≤ n) (hp : pConf n (by omega) < p)
    (hr : 0 < r) (hrR : r < R)
    (hV : ContDiffOn ℝ 2 V (forwardDomain n))
    (hzero : ∀ t ≥ 0, ∀ x, forwardWave V (t,x) = 0)
    (hs : ∀ t ≥ 0, ∀ x, t+r < ‖x‖ → V (t,x) = 0)
    (hf : ∀ x, V (0,x) = f x)
    (hg : ∀ x, derivWithin (fun t => V (t,x)) time 0 = g x)
    (hdec : ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ < m n → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ∀ x : Space n,
      |V (t,x)| ≤ C*(1+t+‖x‖)^(-m n)*(1+|t-‖x‖|)^(-ℓ)) :
    let α := alpha p (one_lt_of_pConf_lt hp)
    let k := jetAdjust (weightedDatum a b p f)
    let Φ := barrierPhi (n := n) α R r
    ∃ (B δ C D : ℝ) (A : ℝ → ℝ), 0 < B ∧ 0 < δ ∧ 0 < C ∧ 0 ≤ D ∧ (∀ T, 0 ≤ A T) ∧
    ∀ ε ∈ Ioo (0:ℝ) δ,
      let w := startWave V k Φ p B ε
      IsWeightedSupersolution p R (weight a b) w ∧
      (∀ x, w (0,x) = ε * f x) ∧
      (∀ x, derivWithin (fun t => w (t,x)) time 0 = ε * g x) ∧
      (∀ t > 0, ∀ x : Space n, ‖x‖ < t+r → 0 < weightedExcess p (weight a b) w (t,x)) ∧
      (∀ t ≥ 0, ∀ x, weightedExcess p (weight a b) w (t,x) ≤ C * ε^p) ∧
      maxMass (total (weightedExcess p (weight a b) w)) ≤ D * ε^p ∧
      (∀ t ≥ 0, ∀ x, ε * V (t,x) ≤ w (t,x)) ∧
      (∀ T, ∀ t ∈ Icc 0 T, ∀ x, ‖w (t,x) - ε*V (t,x)‖ ≤ A T*ε^p) ∧
      (∀ T, ∀ i, ∀ t ∈ Icc 0 T, ∀ x,
        ‖forwardD (coordinateVector i) w (t,x) -
          ε*forwardD (coordinateVector i) V (t,x)‖ ≤ A T*ε^p) ∧
      ((∀ t ≥ 0, ∀ x, V (t,x) = 0) → (∀ t ≥ 0, ∀ x, 0 ≤ w (t,x)) ∧ 0 < w (1,0)) := by
  intro α k Φ
  have hp₁ := one_lt_of_pConf_lt hp
  have hα : 0 < α := div_pos zero_lt_two (sub_pos.mpr hp₁)
  obtain ⟨B,δ,hB,hδ,hlo⟩ := weightedStart_lower ha hb hn hp hr hrR hV hzero hs hf hdec
  obtain ⟨C,hC,hu⟩ := weightedStart_upper ha hb hn hp hr hrR hV hzero hs hf hB
  obtain ⟨D,hD,hm⟩ := uniform_cone_mass n (hr.trans hrR) C
  obtain ⟨A,hA,hcmp⟩ :=
    weightedStart_comparison ha hb hp₁ hr hrR (hV.of_le (by norm_num)) hs hf α B
  refine ⟨B,δ,C,D,A,hB,hδ,hC,hD,hA,?_⟩
  intro ε hε w
  have he := hε.1
  obtain ⟨hw,hw₀,hw₁,hi⟩ := weightedStart_initial ha hb hp₁ he.le hr hrR hV hzero hs hf hg α B
  have hsupp := weightedStart_cone a b hp₁ hrR hs hf α B ε
  obtain ⟨hnn,hstrict⟩ := weighted_excess_on_cone hα hr hrR he (hlo ε hε)
  obtain ⟨hmass,htail⟩ := hm (weightedExcess p (weight a b) w) (ε^p) (Real.rpow_nonneg he.le p)
    (fun _ ht x hx => weightedExcess_outside hp₁ hsupp ht x hx)
    (fun t ht x => ⟨hnn t ht x,hu ε he.le t ht x⟩)
  have hsup : IsWeightedSupersolution p R (weight a b) w := ⟨hw,hsupp,hnn,hi,htail⟩
  have hd := exterior_data hs hf
  exact ⟨hsup,hw₀,hw₁,hstrict,hu ε he.le,hmass,(weightedStart_order ha hb hp₁ hα hr hrR hB he hd V).1,
    (hcmp ε he.le).1,(hcmp ε he.le).2,weightedStart_zero_data ha hb hp₁ hα hr hrR hB he hd⟩

end Strauss.High.Grid
end
