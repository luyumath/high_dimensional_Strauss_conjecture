module

import Strauss
import Mathlib.Tactic.NormNum

/-! Consumers of the three public declarations through a single import.
The high-dimensional estimate uses the very same propagator as the ten-dimensional proof. -/

open MeasureTheory Set Metric
open scoped ContDiff
open Strauss Strauss.High Strauss.High.Grid Strauss.Weak

namespace Strauss.Joint

def Family {n : ℕ} {p : ℝ} (hp : 1 < p) (R : ℝ) (f g : SpatialTest n)
    (W : ℝ × Space n → ℝ) : Prop :=
    let h := hp
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr h.le⟩
    letI : Fact (1 ≤ ENNReal.ofReal (q p h)) := ⟨ENNReal.one_le_ofReal.mpr (q_bounds h).1.le⟩
    ∃ (ε₀ : ℝ) (K : ℝ → ℝ), 0 < ε₀ ∧ (∀ T : ℝ, 0 < T → 0 < K T) ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ u : ℕ → Weak.SolutionCurve n p (q p h),
    (∀ i,
      WeakSolution p ε f g W (u i).value ∧
      (u i).Regular ∧ (u i).Supported R ∧ (u i).HasData ε f g ∧
      ContDiffOn ℝ 1 (u i).inLq time ∧ EqOn (derivWithin (u i).inLq time) (u i).velocity time ∧
      ((fun x : Space n => derivWithin (u i).inLq time 0 x) =ᵐ[volume] fun x => ε * g x) ∧
      ExactLp p (u i).value ∧
      (∀ T : ℝ, 0 < T →
        sSup ((fun t => ‖(u i).inLp t‖^p +
          ‖spacetimeDerivative (u i) t - ε • classicalDerivative (q p h) (fun z => Free.realWave z.1 (realProfile f) (realProfile g) z.2) t‖^(q p h)) ''
          Icc 0 T) ≤ K T * ε^p) ∧
      (f = 0 → g = 0 → (u i).NonnegativeNonzero)) ∧
      ∀ i j, i ≠ j →
        0 < ‖(u i).inLp 1 - (u j).inLp 1‖ ∧
        ¬ (u i).value =ᵐ[spaceTimeMeasure n] (u j).value

/-- Theorem 1.1 with the real free wave in the comparison norm. -/
theorem unweighted {n : ℕ} {p R : ℝ} (hn : 11 ≤ n) (hp : pConf n (by omega) < p)
    (hR : 0 < R) (f g : SpatialTest n) (hs : DataInBall f g R) :
    Family (one_lt_of_pConf_lt hp) R f g (fun _ => 1) := by
  have h := Strauss.High.weakMany hn hp hR f g hs
  rw [comparisonWave_eq_realWave] at h
  exact h

/-- Theorem 1.3 with (1.10) on precisely the sequence in (1.5) and (1.6). -/
theorem weighted {n : ℕ} {p a b R : ℝ} (hn : 11 ≤ n) (hp : pConf n (by omega) < p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 < R) (f g : SpatialTest n) (hs : DataInBall f g R) :
    Family (one_lt_of_pConf_lt hp) R f g (weight a b) := by
  have h := Strauss.High.weightedMany hn hp ha hb hR f g hs
  rw [comparisonWave_eq_realWave] at h
  exact h

open Strauss.Ten Strauss.Free

set_option maxHeartbeats 800000 in
/-- Theorem 1.2 with (1.3) in the common test-function language. -/
theorem ten (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : SpatialTest 10,
    let hf : ContDiff ℝ ∞ ⇑f := f.contDiff
    let hfc : HasCompactSupport ⇑f := f.hasCompactSupport
    let hg : ContDiff ℝ ∞ ⇑g := g.contDiff
    let hgc : HasCompactSupport ⇑g := g.hasCompactSupport
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∃ (u : ℝ × Space 10 → ℝ) (U V : ℝ → L2 10),
      WeakSolution p ε f g (fun _ => 1) u ∧
      ForwardSolution p h₂ h₃ C ε hf hfc hg hgc u U V ∧
      (∃ (v : Lp (StrongBesov 10 (ten_s_pos p h₂ h₃) (eRho0_ne_top p h₂ h₃))
              (tenTime p h₂) timeMeasure)
          (w : Lp (StrongBesov 10 (show 0 < (1:ℝ)/6 by norm_num) (eRho1_ne_top p h₂ h₃))
              (tenTime p h₂) timeMeasure),
          Represents timeMeasure (strongDown (ten_s_pos p h₂ h₃) (eRho0_ne_top p h₂ h₃) 10 ∘ ⇑v) U ∧
          Represents timeMeasure (strongDown (show 0 < (1:ℝ)/6 by norm_num)
            (eRho1_ne_top p h₂ h₃) 10 ∘ ⇑w) U ∧
          ‖v‖ + ‖w‖ ≤ C * ε * (hsNorm (s p h₂ h₃+1) (smoothInitial hf hfc) +
            hsNorm (s p h₂ h₃) (smoothInitial hg hgc))) ∧
      LocalDuhamel p h₂ h₃ ((ε:ℂ) • smoothInitial hf hfc) ((ε:ℂ) • smoothInitial hg hgc) u ∧
      (∀ w : TenPath p h₂ h₃,
        LocalIntegralPath p h₂ h₃ ((ε:ℂ) • smoothInitial hf hfc) ((ε:ℂ) • smoothInitial hg hgc) w →
        PathSections p h₂ h₃ w u timeMeasure ∧
        EqOn U (iterateField p h₂ h₃
          ((ε:ℂ) • smoothInitial hf hfc) ((ε:ℂ) • smoothInitial hg hgc) w) Strauss.time ∧
        EqOn V (linearVelocity
          ((ε:ℂ) • initialLap hf hfc) ((ε:ℂ) • smoothInitial hg hgc) (pathForce p h₂ h₃ w)) Strauss.time) ∧
      (∀ z : ℝ × Space 10 → ℝ,
        LocalDuhamel p h₂ h₃ ((ε:ℂ) • smoothInitial hf hfc) ((ε:ℂ) • smoothInitial hg hgc) z →
        u =ᵐ[spaceTimeMeasure 10] z ∧
        EqOn U (linearField
          ((ε:ℂ) • smoothInitial hf hfc) ((ε:ℂ) • smoothInitial hg hgc) (sectionForce p z)) Strauss.time ∧
        EqOn V (linearVelocity
          ((ε:ℂ) • initialLap hf hfc) ((ε:ℂ) • smoothInitial hg hgc) (sectionForce p z)) Strauss.time ∧
        ∀ W : ℝ → L2 10, RealSections z W → ContinuousOn W Strauss.time → EqOn U W Strauss.time) ∧
      (⇑f = 0 → ⇑g = 0 → ∀ t ≥ 0, U t = 0 ∧ V t = 0 ∧ ∀ᵐ x ∂volume, u (t,x) = 0) ∧
      ∃ w W Z, TimeExtension p h₂ h₃ C ε hf hfc hg hgc u U V w W Z := by
  obtain ⟨C, hC, h⟩ := Strauss.Ten.tenGlobal p h₂ h₃
  refine ⟨C, hC, ?_⟩
  intro f g
  obtain ⟨ε₀, h₀, hu⟩ := h f g f.contDiff f.hasCompactSupport g.contDiff g.hasCompactSupport
  refine ⟨ε₀, h₀, ?_⟩
  intro ε he he'
  obtain ⟨u, U, V, hsol, hrest⟩ := hu ε he he'
  exact ⟨u, U, V, hsol.weakSolution (f := f) (g := g), hsol, hrest⟩

end Strauss.Joint

#check Strauss.High.weakMany
#print axioms Strauss.High.weakMany

#check Strauss.Ten.tenGlobal
#print axioms Strauss.Ten.tenGlobal

#check Strauss.High.weightedMany
#print axioms Strauss.High.weightedMany

#check ContDiffAt.coordinate_laplacian_eq_laplacian
#print axioms ContDiffAt.coordinate_laplacian_eq_laplacian

#check Strauss.Ten.testDt_eq_dt
#print axioms Strauss.Ten.testDt_eq_dt

#check Strauss.Ten.testBox_eq_wave
#print axioms Strauss.Ten.testBox_eq_wave

#check Strauss.Ten.ForwardSolution.weakSolution
#print axioms Strauss.Ten.ForwardSolution.weakSolution

#check Strauss.Ten.localIntegralPath_iff
#print axioms Strauss.Ten.localIntegralPath_iff

#check Strauss.Free.freeCone
#print axioms Strauss.Free.freeCone

#check Strauss.Free.freeFourier
#print axioms Strauss.Free.freeFourier

#check Strauss.High.Grid.comparisonWave_eq_realWave
#print axioms Strauss.High.Grid.comparisonWave_eq_realWave

#check Strauss.High.Grid.comparisonWave_toL2
#print axioms Strauss.High.Grid.comparisonWave_toL2

#check Strauss.High.Grid.comparisonWave_fourier
#print axioms Strauss.High.Grid.comparisonWave_fourier

#check Strauss.High.Grid.comparisonWave_cone
#print axioms Strauss.High.Grid.comparisonWave_cone
#check Strauss.Free.freeConeEnergy
#print axioms Strauss.Free.freeConeEnergy
#check Strauss.Checks.boundOnSlice
#print axioms Strauss.Checks.boundOnSlice

#check Strauss.Joint.unweighted
#print axioms Strauss.Joint.unweighted

#check Strauss.Joint.ten
#print axioms Strauss.Joint.ten

#check Strauss.Joint.weighted
#print axioms Strauss.Joint.weighted


-- Both endpoints and the integral index s = 3.
#check Strauss.Joint.ten 2 (by norm_num) (by norm_num)
#check Strauss.Joint.ten (19 / 7) (by norm_num) (by norm_num)
#check Strauss.Joint.ten 3 (by norm_num) (by norm_num)
