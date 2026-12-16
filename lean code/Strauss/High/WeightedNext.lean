module

public import Strauss.High.WeightedCorrection
public import Strauss.High.WeightedExcess
public import Strauss.High.ClassicalCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The weighted residual for the actual wave operator, including the initial slice. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
open scoped Classical
variable {n : ℕ} {p L R t M c C σ δ r : ℝ} {s : Finset (Index n)} {x : Space n}
variable {ι : Type*} {I : Finset ι}
variable {W w w₀ : ℝ × Space n → ℝ} {K : Set (ℝ × Space n)} {h : SpacetimeTest n}
variable {hp : 1 < p} {a b θ : ℝ} {j : ℕ}

theorem weightedExcess_add_patch (p : ℝ) (hw : ContDiffOn ℝ 2 w (forwardDomain n))
    (ψ : SpacetimeTest n) :
    EqOn (weightedExcess p W (w+⇑ψ)) (weightedUpdate p W (weightedExcess p W w) w ψ) (forwardDomain n) := by
  intro z hz
  have hψ : ContDiffOn ℝ 2 (⇑ψ) (forwardDomain n) :=
    (ψ.contDiff.of_le (by norm_num)).contDiffOn
  rw [weightedExcess, forwardWave_add hw hψ hz, Pi.add_apply, forwardWave_test ψ hz,
    Pi.add_apply, weightedUpdate, weightedExcess]
  ring

theorem WeightedReduction.excess_half (step : WeightedReduction p hp W σ c C (weightedExcess p W w) w K R h)
    (hw : IsWeightedSupersolution p r W w) (ht : 0 ≤ t) (x : Space n) :
    weightedExcess p W w (t,x)/2 ≤ weightedExcess p W (w+⇑h) (t,x) := by
  rw [weightedExcess_add_patch (W := W) p hw.regular h (show (t,x) ∈ forwardDomain n from ht)]
  exact step.half t ht x

theorem WeightedReduction.excess_decay (step : WeightedReduction p hp W σ c C (weightedExcess p W w) w K R h)
    (hw : IsWeightedSupersolution p r W w) :
    maxMass (total (weightedExcess p W (w+⇑h))) ≤ (1-cOne p c/4)*maxMass (total (weightedExcess p W w)) :=
  (maxMass_total_congr (weightedExcess_add_patch (W := W) p hw.regular h)).trans_le step.decay

theorem WeightedReduction.traces (step : WeightedReduction p hp W σ c C (weightedExcess p W w) w K R h)
    (hw : IsWeightedSupersolution p r W w) (x : Space n) :
    (w+⇑h) (0,x) = w (0,x) ∧
    derivWithin (fun s => (w+⇑h) (s,x)) time 0 = derivWithin (fun s => w (s,x)) time 0 := by
  have h₁ : ContDiffOn ℝ 1 w (forwardDomain n) := hw.regular.of_le (by norm_num)
  have h₂ : ContDiffOn ℝ 1 (⇑h) (forwardDomain n) := (h.contDiff.of_le (by simp)).contDiffOn
  have hz : (0,x) ∈ forwardDomain n := le_refl (0 : ℝ)
  obtain ⟨ha,hb⟩ := step.initial x
  refine ⟨by rw [Pi.add_apply,ha,add_zero],?_⟩
  refine (forwardD_initial (w := w + ⇑h) (h₁.add h₂) x).symm.trans
    (Eq.trans ?_ (forwardD_initial h₁ x))
  rw [forwardD_add h₁ h₂ (1,0) hz, Pi.add_apply, forwardD_test h (1,0) hz]
  exact (congrArg (forwardD (1,0) w (0,x) + ·) hb).trans (add_zero _)

theorem WeightedReduction.next (step : WeightedReduction p hp W σ c C (weightedExcess p W w) w K R h)
    (hw : IsWeightedSupersolution p r W w) : IsWeightedSupersolution p r W (w+⇑h) := by
  have he := weightedExcess_add_patch (W := W) p hw.regular h
  refine ⟨hw.regular.add (h.contDiff.of_le (by norm_num)).contDiffOn, ?_, ?_, ?_,
    mass_tail_congr he.symm (weightedUpdate_tail (W := W) p w h hw.tail)⟩
  · intro t ht x hx
    have hz := hw.outside hp t ht x hx
    have hzero : (t,x) ∉ tsupport h :=
      fun hs => (show 0 < weightedExcess p W w (t,x) from (step.supp hs).2).ne' hz
    rw [Pi.add_apply,hw.cone t ht x hx,(patch_vanish h hzero).1,add_zero]
  · intro t ht x
    exact (div_nonneg (hw.pos t ht x) zero_le_two).trans (step.excess_half hw ht x)
  · intro x
    exact (he (show (0,x) ∈ forwardDomain n from (le_refl (0 : ℝ)))).trans (weightedUpdate_zero w step.supp (hw.initial x))

end Strauss.High.Grid
end
