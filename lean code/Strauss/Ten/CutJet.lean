module

public import Strauss.Ten.LowDeriv
public import Strauss.Ten.Vendor.TauCompat.Analysis.Distribution.TemperedDistribution.SmulLeft

/-! The fixed cutoff and the differentiated factors of its dilates in §5.1. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open LineDeriv Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


/-- The cutoff is real, equals one on the closed unit ball and vanishes outside radius two. -/
def zeta : 𝓢(Space n, ℂ) := Rd.cutoffSchwartz 1 2 one_pos one_lt_two

theorem zeta_one {x : Space n} (hx : ‖x‖ ≤ 1) : zeta x = 1 :=
  Rd.cutoff_eq_one one_pos one_lt_two hx

theorem zeta_real (x : Space n) : (zeta x).im = 0 := rfl

theorem zeta_compact : HasCompactSupport (⇑(zeta (n := n))) :=
  Rd.hasCompactSupport_cutoff one_pos one_lt_two

/-- A term with precisely l derivatives on the spatial cutoff, at radius R+1. -/
def cutJet (R l : ℕ) (ψ : 𝓢(Space n, ℂ)) (x : Space n) : ℂ :=
  ((R:ℝ)+1)⁻¹ ^ l • ψ (((R:ℝ)+1)⁻¹ • x)

theorem cutJet_temperate (R l : ℕ) (ψ : 𝓢(Space n, ℂ)) : (cutJet R l ψ).HasTemperateGrowth := by
  have h : (fun x : Space n ↦ ((R:ℝ)+1)⁻¹ • x).HasTemperateGrowth :=
    ((Function.HasTemperateGrowth.const ((R:ℝ)+1)⁻¹).smul Function.HasTemperateGrowth.id)
  exact (Function.HasTemperateGrowth.const (((R:ℝ)+1)⁻¹ ^ l)).smul (ψ.hasTemperateGrowth.comp h)

theorem cutJet_compact (R : ℕ) : HasCompactSupport (cutJet R 0 (zeta (n := n))) := by
  unfold cutJet
  simpa only [pow_zero, one_smul] using
    (zeta_compact (n := n)).comp_smul (show ((R:ℝ)+1)⁻¹ ≠ 0 by positivity)

theorem cutJet_deriv (R l : ℕ) (ψ : 𝓢(Space n, ℂ)) (v : Space n) :
    (fun x ↦ fderiv ℝ (cutJet R l ψ) x v) = cutJet R (l+1) (∂_{v} ψ) := by
  funext x
  let c := ((R:ℝ)+1)⁻¹
  have hd : DifferentiableAt ℝ (fun y ↦ ψ (c • y)) x :=
    ψ.differentiableAt.comp x (differentiableAt_id.const_smul c)
  change fderiv ℝ (c ^ l • (fun y ↦ ψ (c • y))) x v = c ^ (l+1) • (∂_{v} ψ) (c • x)
  rw [fderiv_const_smul hd, fderiv_comp_smul, smul_apply,
    smul_apply, smul_smul, pow_succ,
    SchwartzMap.lineDerivOp_apply, ψ.differentiableAt.lineDeriv_eq_fderiv]

def cutDistrib (R l : ℕ) (ψ : 𝓢(Space n, ℂ)) (u : 𝓢'(Space n, ℂ)) : 𝓢'(Space n, ℂ) :=
  TemperedDistribution.smulLeftCLM ℂ (cutJet R l ψ) u

theorem cutDistrib_deriv (R l : ℕ) (ψ : 𝓢(Space n, ℂ)) (u : 𝓢'(Space n, ℂ)) (v : Space n) :
    ∂_{v} (cutDistrib R l ψ u) = cutDistrib R (l+1) (∂_{v} ψ) u + cutDistrib R l ψ (∂_{v} u) := by
  unfold cutDistrib
  rw [TemperedDistribution.lineDerivOp_smulLeftCLM (cutJet_temperate R l ψ), cutJet_deriv]

end Strauss.Ten
