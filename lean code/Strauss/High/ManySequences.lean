module

public import Strauss.High.SeparateSlices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

/-! Infinitely many limits from one initial supersolution whose excess is positive inside the cone. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p : ℝ}

theorem many_sequences (hn : 11 ≤ n) (hp : pConf n (by omega) < p) :
    let h := one_lt_of_pConf_lt hp
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr h.le⟩
    letI : Fact (1 ≤ ENNReal.ofReal (q p h)) := ⟨ENNReal.one_le_ofReal.mpr (q_bounds h).1.le⟩
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ 0 < cOne p c / 4 ∧ cOne p c / 4 < 1 ∧
    ∀ (r : ℝ) (w₀ : ℝ × Space n → ℝ), IsSupersolution p r w₀ →
    ∀ (ε : ℝ) (f g : SpatialTest n), (∀ x, w₀ (0,x) = ε * f x) →
    (∀ x, derivWithin (fun t => w₀ (t,x)) time 0 = ε * g x) →
    (∀ t : ℝ, 0 < t → ∀ x : Space n, ‖x‖ < t → 0 < excess p w₀ (t,x)) →
    ∃ (τ : ℕ → Ioc (0 : ℝ) 1)
      (S : ∀ i, CorrectionSequence p h r (τ i : ℝ) c C w₀)
      (u : ℕ → Weak.SolutionCurve n p (q p h)),
    (τ 0 : ℝ) = 1 ∧
    (∀ i, (S i).ConvergesTo (u i) ∧
      WeakSolution p ε f g (fun _ => 1) (u i).value ∧
      (u i).Regular ∧ (u i).Supported r ∧ (u i).HasData ε f g ∧
      ContDiffOn ℝ 1 (u i).inLq time ∧ EqOn (derivWithin (u i).inLq time) (u i).velocity time ∧
      ((fun x : Space n => derivWithin (u i).inLq time 0 x) =ᵐ[volume] fun x => ε * g x) ∧
      ExactLp p (u i).value ∧
      ((∀ t : ℝ, 0 ≤ t → ∀ x : Space n, 0 ≤ w₀ (t,x)) → 0 < w₀ (1,0) →
        (u i).NonnegativeNonzero)) ∧
      ∀ i j, i ≠ j →
        0 < ‖(u i).inLp 1 - (u j).inLp 1‖ ∧
        ¬ (u i).value =ᵐ[spaceTimeMeasure n] (u j).value := by
  intro h
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr h.le⟩
  let : Fact (1 ≤ ENNReal.ofReal (q p h)) := ⟨ENNReal.one_le_ofReal.mpr (q_bounds h).1.le⟩
  obtain ⟨c,C,hc,hC,hθ,hθ',hseq⟩ := weak_sequence hn hp
  refine ⟨c,C,hc,hC,hθ,hθ',?_⟩
  intro r w₀ hw ε f g hf hg hE
  choose S v hv using (fun a : Ioc (0 : ℝ) 1 =>
    hseq r w₀ hw ε f g hf hg a a.property.1 a.property.2)
  have hr (a) := (hv a).2.2.1
  have hs (a) := (hv a).2.2.2.1
  have he (a) : ExactLp p (v a).value := by
    obtain ⟨hl,_,hu,_,_,_,_,_,hlocal⟩ := hv a
    exact hl.exactLp hu hE hlocal
  obtain ⟨τ,hzero,hd⟩ :=
    separate_slices hw hC hθ hθ' hE v S (fun a => (hv a).1) hr hs he
  refine ⟨τ,fun i => S (τ i),fun i => v (τ i),hzero,?_,hd⟩
  intro i
  obtain ⟨hl,hwk,hu,hsu,hdata,hc₁,ht,hv₀,_⟩ := hv (τ i)
  exact ⟨hl,hwk,hu,hsu,hdata,hc₁,ht,hv₀,he (τ i),hl.nonnegative_nonzero hu⟩

end Strauss.High.Grid
end
