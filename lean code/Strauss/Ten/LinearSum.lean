module

public import Strauss.Ten.LinearPath

/-! The linear response as both a continuous-space field and a path in the iteration space. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

def linearField (h k : L2 10) (F : ℝ → L2 10) : ℝ → L2 10 :=
  TauCeti.waveDuhamelSolution ℂ h k F

theorem linearField_eq (h k : L2 10) (F : ℝ → L2 10) :
    linearField h k F = (fun t ↦ wave t h k) + duhamel F := by
  funext t
  rw [linearField,TauCeti.waveDuhamelSolution_def,Pi.add_apply,wave_eq_propagators,duhamel_def]

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3) {μ ν : Measure ℝ}


def linearPath (h k : L2 10) (F : ℝ → L2 10) : TenPath p h₂ h₃ :=
  freePath p h₂ h₃ h k + duhamelPath p h₂ h₃ F

theorem linear_path_bound {C₀ : ℝ} (hc : HighBound p h₂ h₃ C₀)
    {h k : L2 10} {F : ℝ → L2 10} (hh : MemHs (s p h₂ h₃ + 1) h)
    (hk : MemHs (s p h₂ h₃) k) (hF : IntegrableHs (s p h₂ h₃) F forwardTime) :
    Represents forwardTime (linearPath p h₂ h₃ h k F) (linearField h k F) ∧
    InTenBesov p h₂ h₃ (linearPath p h₂ h₃ h k F) forwardTime ∧
    pathSize p h₂ h₃ (linearPath p h₂ h₃ h k F) forwardTime ≤
      ENNReal.ofReal C₀ * linearSize (s p h₂ h₃) h k F := by
  obtain ⟨hu,hv,hu',hv',hb⟩ := hc h k F hh hk hF
  have hs := timeBesov_add (s p h₂ h₃) (eRho0_ne_top p h₂ h₃)
    (one_le_two.trans (time_two_le p h₂)) hu'.1 hv'.1
  rw [linearField_eq]
  exact ⟨represents_add hu hv,⟨hu'.1.add hv'.1,ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨hu'.2,hv'.2⟩) hs⟩,hs.trans hb⟩

end Strauss.Ten
