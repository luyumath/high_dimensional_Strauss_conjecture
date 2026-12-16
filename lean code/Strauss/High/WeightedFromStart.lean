module

public import Strauss.High.WeightedMany
public import Strauss.High.FromSupersolutions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choosing the smallness threshold and all finite-time constants before epsilon. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {p a b : ℝ}

theorem weighted_solutions_from_supersolutions (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : 11 ≤ n) (hp : pConf n (by omega) < p)
    (V : ℝ × Space n → ℝ) (f g : SpatialTest n) (r : ℝ)
    (hV : ContDiffOn ℝ 1 V (forwardDomain n))
    (hsV : ∀ t ≥ 0, ∀ x, t+r < ‖x‖ → V (t,x) = 0)
    {D δ : ℝ} {A : ℝ → ℝ} (hD : 0 ≤ D) (hδ : 0 < δ) (hA : ∀ T, 0 < T → 0 ≤ A T)
    (hstart : ∀ ε : ℝ, 0 < ε → ε < δ → ∃ w₀ : ℝ × Space n → ℝ,
      IsWeightedSupersolution p r (weight a b) w₀ ∧ (∀ x, w₀ (0,x) = ε * f x) ∧
      (∀ x, derivWithin (fun t => w₀ (t,x)) time 0 = ε * g x) ∧
      (∀ t : ℝ, 0 < t → ∀ x : Space n, ‖x‖ < t → 0 < weightedExcess p (weight a b) w₀ (t,x)) ∧
      maxMass (total (weightedExcess p (weight a b) w₀)) ≤ D * ε^p ∧
      (∀ T : ℝ, 0 < T → ∀ t ∈ Icc 0 T, ∀ x, ‖w₀ (t,x) - ε * V (t,x)‖ ≤ A T * ε^p) ∧
      (∀ T : ℝ, 0 < T → ∀ i, ∀ t ∈ Icc 0 T, ∀ x,
        ‖forwardD (coordinateVector i) w₀ (t,x) - ε * forwardD (coordinateVector i) V (t,x)‖ ≤
          A T * ε^p) ∧
      (f = 0 → g = 0 → (∀ t : ℝ, 0 ≤ t → ∀ x : Space n, 0 ≤ w₀ (t,x)) ∧
        0 < w₀ (1,0))) :
    let h := one_lt_of_pConf_lt hp
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr h.le⟩
    letI : Fact (1 ≤ ENNReal.ofReal (q p h)) := ⟨ENNReal.one_le_ofReal.mpr (q_bounds h).1.le⟩
    ∃ (ε₀ : ℝ) (K : ℝ → ℝ), 0 < ε₀ ∧ (∀ T : ℝ, 0 < T → 0 < K T) ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ u : ℕ → Weak.SolutionCurve n p (q p h),
    (∀ i,
      WeakSolution p ε f g (weight a b) (u i).value ∧
      (u i).Regular ∧ (u i).Supported r ∧ (u i).HasData ε f g ∧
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
  intro h
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr h.le⟩
  let : Fact (1 ≤ ENNReal.ofReal (q p h)) := ⟨ENNReal.one_le_ofReal.mpr (q_bounds h).1.le⟩
  obtain ⟨c,C,_,hC,hθ,hθ',hseq⟩ := weighted_many_sequences hn hp
  have hbound (T : ℝ) (hT : 0 < T) :=
    weighted_uniform_bound ha hb h hC hθ hθ' (hA T hT) hD hT.le hV hsV
  let K : ℝ → ℝ := fun T => if ht : 0 < T then (hbound T ht).choose else 1
  refine ⟨min δ 1,K,lt_min hδ zero_lt_one,?_,?_⟩
  · intro T hT
    simpa only [K,dite_eq_left hT] using (hbound T hT).choose_spec.1
  intro ε he he'
  obtain ⟨w₀,hw,hf,hg,hE,hM,hwV,hdV,hzero⟩ := hstart ε he (lt_min_iff.mp he').1
  obtain ⟨τ,S,u,_,hl,hd⟩ := hseq a b ha hb r w₀ hw ε f g hf hg hE
  refine ⟨u,?_,hd⟩
  intro i
  obtain ⟨hs,hwk,hur,hsu,hdata,hc₁,ht,hv,hex,hz⟩ := hl i
  refine ⟨hwk,hur,hsu,hdata,hc₁,ht,hv,hex,?_,?_⟩
  · intro T hT
    simp only [K,dite_eq_left hT]
    exact (hbound T hT).choose_spec.2 he (lt_min_iff.mp he').2.le (τ i).property.1 hs hM
      (hwV T hT) (hdV T hT)
  · intro hf₀ hg₀
    exact hz (hzero hf₀ hg₀).1 (hzero hf₀ hg₀).2

end Strauss.High.Grid
end
