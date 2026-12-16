module

public import Strauss.Ten.TraceJoin

/-! The initial boundary data and the strong full-line trace for the reflected solution. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set Metric
open scoped ContDiff

namespace Strauss.Ten
open Strauss.Free

variable {p : ℝ} {h₂ : 2 ≤ p} {h₃ : p ≤ 3} {C ε : ℝ}
variable {f g : Space 10 → ℝ} {hf : ContDiff ℝ ∞ f} {hfc : HasCompactSupport f}
  {hg : ContDiff ℝ ∞ g} {hgc : HasCompactSupport g}
variable {u : ℝ × Space 10 → ℝ} {U V : ℝ → L2 10}
variable {w ψ : ℝ × Space 10 → ℝ} {W Z : ℝ → L2 10}

theorem matching_traces (hu : ForwardSolution p h₂ h₃ C ε hf hfc hg hgc u U V)
    (hw : ForwardSolution p h₂ h₃ C ε hf hfc hg.neg hgc.neg w W Z) :
    U 0 = W 0 ∧ V 0 = -Z 0 := by
  refine ⟨hu.position.trans hw.position.symm,?_⟩
  rw [hu.speed,hw.speed,smoothInitial_neg,smul_neg,neg_neg]

theorem extend_trace (hu : ForwardSolution p h₂ h₃ C ε hf hfc hg hgc u U V)
    (hw : ForwardSolution p h₂ h₃ C ε hf hfc hg.neg hgc.neg w W Z) :
    HasTimeTrace (s p h₂ h₃) (extendCurve U W) (extendCurve V (-Z)) univ :=
  trace_extendCurve (halfLineTrace hu.trace) (halfLineTrace hw.trace)
    (matching_traces hu hw).1 (matching_traces hu hw).2

theorem extend_regularity (hu : ForwardSolution p h₂ h₃ C ε hf hfc hg hgc u U V)
    (hw : ForwardSolution p h₂ h₃ C ε hf hfc hg.neg hgc.neg w W Z) :
    Continuous (fun t ↦ hsValue (s p h₂ h₃ + 1) (extendCurve U W t)) ∧
    ContDiff ℝ 1 (fun t ↦ hsValue (s p h₂ h₃) (extendCurve U W t)) :=
  ⟨continuousOn_univ.mp (extend_trace hu hw).continuous_high,
    contDiffOn_univ.mp ((extend_trace hu hw).c1 uniqueDiffOn_univ)⟩

theorem extend_initial (hu : ForwardSolution p h₂ h₃ C ε hf hfc hg hgc u U V)
    (hw : ForwardSolution p h₂ h₃ C ε hf hfc hg.neg hgc.neg w W Z) :
    extendCurve U W 0 = (ε:ℂ) • smoothInitial hf hfc ∧
    deriv (extendCurve U W) 0 = (ε:ℂ) • smoothInitial hg hgc ∧
    deriv (fun t ↦ hsValue (s p h₂ h₃) (extendCurve U W t)) 0 =
      hsValue (s p h₂ h₃) ((ε:ℂ) • smoothInitial hg hgc) := by
  have h := extend_trace hu hw
  have hd := hasDerivWithinAt_univ.mp (h.physical_deriv (ten_s_pos p h₂ h₃).le (mem_univ 0))
  have hd' := hasDerivWithinAt_univ.mp (h.derivative 0 (mem_univ 0))
  rw [hd.deriv,hd'.deriv,extendCurve_future le_rfl,extendCurve_future le_rfl,
    hu.position,hu.speed]
  exact ⟨rfl,rfl,rfl⟩

end Strauss.Ten
