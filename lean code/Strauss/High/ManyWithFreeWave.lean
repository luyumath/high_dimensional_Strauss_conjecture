module

public import Strauss.High.StartAssembly
public import Strauss.High.FromSupersolutions
public import Strauss.High.DataRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Section 4.1 with an explicit free wave input. The estimates of Section 2.2 remain to be supplied. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {a b p r R t T ε m₀ : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}
variable {Φ Ψ : ℝ × Space n → ℝ} {A B C D : ℝ}

/-- This implication still requires the linear wave, finite propagation and decay. -/
theorem many_of_free_bounds (hn : 11 ≤ n) (hp : pConf n (by omega) < p)
    (hR : 0 < R) (hsf : tsupport f ⊆ ball (0 : Space n) R)
    (hsg : tsupport g ⊆ ball (0 : Space n) R)
    (hV : ContDiffOn ℝ 2 V (forwardDomain n))
    (hzero : ∀ t ≥ 0, ∀ x, forwardWave V (t,x) = 0)
    (hf : ∀ x, V (0,x) = f x) (hg : ∀ x, derivWithin (fun t => V (t,x)) time 0 = g x)
    (hs : ∀ b > 0, tsupport f ∪ tsupport g ⊆ ball (0 : Space n) b →
      ∀ t ≥ 0, ∀ x, t+b < ‖x‖ → V (t,x) = 0)
    (hdec : ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ < m n → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ∀ x : Space n,
      |V (t,x)| ≤ C*(1+t+‖x‖)^(-m n)*(1+|t-‖x‖|)^(-ℓ))
    (hnull : f = 0 → g = 0 → ∀ t ≥ 0, ∀ x, V (t,x) = 0) :
    let h := one_lt_of_pConf_lt hp
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr h.le⟩
    letI : Fact (1 ≤ ENNReal.ofReal (q p h)) := ⟨ENNReal.one_le_ofReal.mpr (q_bounds h).1.le⟩
    ∃ (ε₀ : ℝ) (K : ℝ → ℝ), 0 < ε₀ ∧ (∀ T : ℝ, 0 < T → 0 < K T) ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ u : ℕ → Weak.SolutionCurve n p (q p h),
    (∀ i,
      WeakSolution p ε f g (fun _ => 1) (u i).value ∧
      (u i).Regular ∧ (u i).Supported R ∧ (u i).HasData ε f g ∧
      ContDiffOn ℝ 1 (u i).inLq time ∧ EqOn (derivWithin (u i).inLq time) (u i).velocity time ∧
      ((fun x : Space n => derivWithin (u i).inLq time 0 x) =ᵐ[volume] fun x => ε * g x) ∧
      ExactLp p (u i).value ∧
      (∀ T : ℝ, 0 < T →
        sSup ((fun t => ‖(u i).inLp t‖^p +
          ‖spacetimeDerivative (u i) t - ε • classicalDerivative (q p h) V t‖^(q p h)) ''
          Icc 0 T) ≤ K T * ε^p) ∧
      (f = 0 → g = 0 → (u i).NonnegativeNonzero)) ∧
      ∀ i j, i ≠ j →
        0 < ‖(u i).inLp 1 - (u j).inLp 1‖ ∧
        ¬ (u i).value =ᵐ[spaceTimeMeasure n] (u j).value := by
  obtain ⟨b,hb,hbR,hsub,_,_⟩ := data_radius hR hsf hsg
  have hsb := hs b hb hsub
  have hsR : ∀ t ≥ 0, ∀ x, t+R < ‖x‖ → V (t,x) = 0 :=
    fun t ht x hx => hsb t ht x ((add_lt_add_right hbR t).trans hx)
  obtain ⟨B,δ,C,D,A,_,hδ,_,hD,hA,hinit⟩ :=
    initialSupersolution hn hp hb hbR hV hzero hsb hf hg hdec
  refine solutions_from_supersolutions hn hp V f g R (hV.of_le (by norm_num)) hsR
    hD hδ (fun T _ => hA T) ?_
  intro ε he he'
  obtain ⟨hw,hf',hg',hpos,_,hm,_,hu,hd,hz⟩ := hinit ε ⟨he,he'⟩
  exact ⟨_,hw,hf',hg',fun t ht x hx => hpos t ht x (hx.trans (lt_add_of_pos_right _ hb)),
    hm,fun T _ => hu T,fun T _ => hd T,fun h₁ h₂ => hz (hnull h₁ h₂)⟩

end Strauss.High.Grid
end
