module

public import Strauss.Ten.TenPaths

/-! Realize the two linear estimates with a common constant on the spatial representatives. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3) {μ ν : Measure ℝ}


def freePath (h k : L2 10) : TenPath p h₂ h₃ :=
  waveCast (eRho0 p h₂ h₃) (fun t ↦ wave t h k)

def duhamelPath (F : ℝ → L2 10) : TenPath p h₂ h₃ :=
  waveCast (eRho0 p h₂ h₃) (duhamel F)

def linearSize (σ : ℝ) (h k : L2 10) (F : ℝ → L2 10) :=
  eHsNorm (σ+1) h + eHsNorm σ k + timeHs σ F forwardTime

def HighBound (C₀ : ℝ) : Prop :=
  ∀ (h k : L2 10) (F : ℝ → L2 10), MemHs (s p h₂ h₃+1) h → MemHs (s p h₂ h₃) k →
    IntegrableHs (s p h₂ h₃) F forwardTime →
    Represents forwardTime (freePath p h₂ h₃ h k) (fun t ↦ wave t h k) ∧
    Represents forwardTime (duhamelPath p h₂ h₃ F) (duhamel F) ∧
    InTenBesov p h₂ h₃ (freePath p h₂ h₃ h k) forwardTime ∧
    InTenBesov p h₂ h₃ (duhamelPath p h₂ h₃ F) forwardTime ∧
    pathSize p h₂ h₃ (freePath p h₂ h₃ h k) forwardTime +
      pathSize p h₂ h₃ (duhamelPath p h₂ h₃ F) forwardTime ≤
        ENNReal.ofReal C₀ * linearSize (s p h₂ h₃) h k F

def LowBound (C₀ : ℝ) : Prop :=
  ∀ F : ℝ → L2 10, Integrable F forwardTime →
    waveMixed (duhamel F) (ENNReal.ofReal p) (eRho0 p h₂ h₃) forwardTime ≤
      ENNReal.ofReal C₀ * eLpNorm F 1 forwardTime

theorem linear_bounds :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ HighBound p h₂ h₃ C₀ ∧ LowBound p h₂ h₃ C₀ := by
  obtain ⟨C,_,hb,hl⟩ := tenLinear p h₂ h₃
  have hc := ENNReal.ofReal_le_ofReal (le_max_left C 1)
  refine ⟨max C 1,le_max_right _ _,fun h k F hh hk hF ↦ ?_,fun F hF ↦
    (hl F hF).trans (mul_le_mul_left hc _)⟩
  obtain ⟨hL,ht⟩ := hb h k F hh hk hF
  obtain ⟨h₁,h₂'⟩ := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top ht hL)
  have hs := ten_s_pos p h₂ h₃
  have hr := eRho0_ne_top p h₂ h₃
  have ha := timeExponent_pos p h₂
  obtain ⟨hu,hu',_,eu⟩ := waveCast_besov hs hr ha
    (continuous_wave_L2 h k).aestronglyMeasurable h₁
  obtain ⟨hv,hv',_,ev⟩ := waveCast_besov hs hr ha
    (duhamel_meas (integrable_of_integrableHs hs.le hF).aestronglyMeasurable) h₂'
  exact ⟨hu,hv,hu',hv',(congrArg₂ (· + ·) eu ev).le.trans (hL.trans (mul_le_mul_left hc _))⟩

end Strauss.Ten
