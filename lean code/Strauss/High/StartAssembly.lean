module

public import Strauss.High.StartOrder
public import Strauss.High.StartC1
public import Strauss.High.ConeMass
public import Strauss.High.Supersolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The conclusions of the initial supersolution proposition used in the proof of Theorem 1.1. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {a b p r R t T ε m₀ : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}
variable {Φ Ψ : ℝ × Space n → ℝ} {A B C D : ℝ}

/-- The constants, the threshold and the function of T are chosen before ε. -/
theorem initialSupersolution (hn : 11 ≤ n) (hp : pConf n (by omega) < p)
    (hb : 0 < b) (hbR : b < R)
    (hV : ContDiffOn ℝ 2 V (forwardDomain n))
    (hzero : ∀ t ≥ 0, ∀ x, forwardWave V (t,x) = 0)
    (hs : ∀ t ≥ 0, ∀ x, t+b < ‖x‖ → V (t,x) = 0)
    (hf : ∀ x, V (0,x) = f x)
    (hg : ∀ x, derivWithin (fun t => V (t,x)) time 0 = g x)
    (hdec : ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ < m n → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ∀ x : Space n,
      |V (t,x)| ≤ C*(1+t+‖x‖)^(-m n)*(1+|t-‖x‖|)^(-ℓ)) :
    let a := alpha p (one_lt_of_pConf_lt hp)
    let k := jetAdjust (fun y => |f y|^p)
    let Φ := barrierPhi (n := n) a R b
    ∃ (B δ C D : ℝ) (A : ℝ → ℝ), 0 < B ∧ 0 < δ ∧ 0 < C ∧ 0 ≤ D ∧ (∀ T, 0 ≤ A T) ∧
    ∀ ε ∈ Ioo (0:ℝ) δ,
      let w := startWave V k Φ p B ε
      IsSupersolution p R w ∧
      (∀ x, w (0,x) = ε * f x) ∧
      (∀ x, derivWithin (fun t => w (t,x)) time 0 = ε * g x) ∧
      (∀ t > 0, ∀ x : Space n, ‖x‖ < t+b → 0 < excess p w (t,x)) ∧
      (∀ t ≥ 0, ∀ x, excess p w (t,x) ≤ C * ε^p) ∧
      maxMass (total (excess p w)) ≤ D * ε^p ∧
      (∀ t ≥ 0, ∀ x, ε * V (t,x) ≤ w (t,x)) ∧
      (∀ T, ∀ t ∈ Icc 0 T, ∀ x, ‖w (t,x) - ε*V (t,x)‖ ≤ A T*ε^p) ∧
      (∀ T, ∀ i, ∀ t ∈ Icc 0 T, ∀ x,
        ‖forwardD (coordinateVector i) w (t,x) -
          ε*forwardD (coordinateVector i) V (t,x)‖ ≤ A T*ε^p) ∧
      ((∀ t ≥ 0, ∀ x, V (t,x) = 0) → (∀ t ≥ 0, ∀ x, 0 ≤ w (t,x)) ∧ 0 < w (1,0)) := by
  intro a k Φ
  have hp₁ := one_lt_of_pConf_lt hp
  have ha : 0 < a := div_pos zero_lt_two (sub_pos.mpr hp₁)
  obtain ⟨B,δ,hB,hδ,hlo⟩ := startWave_lower hn hp hb hbR hV hzero hs hf hdec
  obtain ⟨C,hC,hu⟩ := startWave_upper hn hp hb hbR hV hzero hs hf hB
  obtain ⟨D,hD,hm⟩ := uniform_cone_mass n (hb.trans hbR) C
  obtain ⟨A,hA,hcmp⟩ :=
    startWave_comparison hp₁ hb hbR (hV.of_le (by norm_num)) hs hf a B
  refine ⟨B,δ,C,D,A,hB,hδ,hC,hD,hA,?_⟩
  intro ε hε w
  have he := hε.1
  obtain ⟨hw,hw₀,hw₁,hi⟩ := startWave_initial hp₁ he.le hb hbR hV hzero hs hf hg a B
  have hsupp := startWave_cone hp₁ hbR hs hf a B ε
  obtain ⟨hnn,hstrict⟩ := excess_on_cone ha hb hbR he (hlo ε hε)
  obtain ⟨hmass,htail⟩ := hm (excess p w) (ε^p) (Real.rpow_nonneg he.le p)
    (fun _ ht x hx => excess_outside hp₁ hsupp ht x hx)
    (fun t ht x => ⟨hnn t ht x,hu ε he.le t ht x⟩)
  have hsup : IsSupersolution p R w := ⟨hw,hsupp,hnn,hi,htail⟩
  have hd := exterior_data hs hf
  exact ⟨hsup,hw₀,hw₁,hstrict,hu ε he.le,hmass,(startWave_order hp₁ ha hb hbR hB he hd V).1,
    (hcmp ε he.le).1,(hcmp ε he.le).2,startWave_zero_data hp₁ ha hb hbR hB he hd⟩

end Strauss.High.Grid
end
