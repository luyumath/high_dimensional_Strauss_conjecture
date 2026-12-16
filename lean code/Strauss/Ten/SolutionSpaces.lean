module

public import Strauss.Ten.BochnerPath

/-! Both Bochner spaces and the real-valued norm inequality (1.9) on the same forward field. -/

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

set_option maxHeartbeats 800000 in
theorem ForwardSolution.bochner (hu : ForwardSolution p h₂ h₃ C ε hf hfc hg hgc u U V)
    (hC : 0 ≤ C) (he : 0 ≤ ε) :
    ∃ (v : Lp (StrongBesov 10 (ten_s_pos p h₂ h₃) (eRho0_ne_top p h₂ h₃))
          (tenTime p h₂) timeMeasure)
      (w : Lp (StrongBesov 10 (show 0 < (1:ℝ)/6 by norm_num) (eRho1_ne_top p h₂ h₃))
          (tenTime p h₂) timeMeasure),
      Represents timeMeasure (strongDown (ten_s_pos p h₂ h₃) (eRho0_ne_top p h₂ h₃) 10 ∘ ⇑v) U ∧
      Represents timeMeasure (strongDown (show 0 < (1:ℝ)/6 by norm_num)
        (eRho1_ne_top p h₂ h₃) 10 ∘ ⇑w) U ∧
      ‖v‖ + ‖w‖ ≤ C * ε * (hsNorm (s p h₂ h₃+1) (smoothInitial hf hfc) +
        hsNorm (s p h₂ h₃) (smoothInitial hg hgc)) := by
  obtain ⟨v,hv,hs,_⟩ := hu.path
  have hm : ∀ᵐ t ∂timeMeasure, 0 ≤ t := ae_restrict_mem measurableSet_Ici
  have h : Represents timeMeasure v U := by
    filter_upwards [hs,hm] with t ht ht'
    exact ht.trans (hu.sections.2 t ht')
  obtain ⟨z,hz,hn⟩ := bochner_represents (a := tenTime p h₂) (ten_s_pos p h₂ h₃)
    (eRho0_ne_top p h₂ h₃) hv h
  obtain ⟨w,hw,hn'⟩ := bochner_represents (a := tenTime p h₂) (show 0 < (1:ℝ)/6 by norm_num)
    (eRho1_ne_top p h₂ h₃) (higher_time_mem p h₂ h₃ hv).1 (higher_represents p h₂ h₃ hv h)
  refine ⟨z,w,hz,hw,?_⟩
  have hle := mul_nonneg (mul_nonneg hC he)
    (dataSize_nonneg (s p h₂ h₃) (smoothInitial hf hfc) (smoothInitial hg hgc))
  apply (ENNReal.ofReal_le_ofReal_iff hle).mp
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),hn,hn']
  exact hu.bound

end Strauss.Ten
