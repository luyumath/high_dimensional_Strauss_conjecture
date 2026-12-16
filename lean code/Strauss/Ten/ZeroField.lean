module

public import Strauss.Ten.RealComparison

/-! A zero radius forces both traces and every spatial section to vanish. -/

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

theorem smoothInitial_zero (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (h : f = 0) : smoothInitial hf hfc = 0 := by
  apply Lp.ext
  filter_upwards [smoothInitial_ae hf hfc,Lp.coeFn_zero ℂ 2 (volume : Measure (Space 10))]
    with x hx hx'
  rw [hx,hx',h,Pi.zero_apply,Pi.zero_apply,Complex.ofReal_zero]

theorem ForwardSolution.zero_ae (hu : ForwardSolution p h₂ h₃ C ε hf hfc hg hgc u U V)
    (h : f = 0) (h' : g = 0) : U =ᵐ[timeMeasure] 0 := by
  obtain ⟨v,hv,he,hm⟩ := hu.path
  rw [smoothInitial_zero hf hfc h,smoothInitial_zero hg hgc h',tenRadius_zero,
    ENNReal.ofReal_zero] at hm
  obtain ⟨_,_,hl⟩ := timeBesov_embed 10 (eRho0_ne_top p h₂ h₃) (ten_s_pos p h₂ h₃)
  have hp := ENNReal.ofReal_pos.mpr (two_pos.trans_le h₂)
  have hz : eLpNorm v (ENNReal.ofReal p) timeMeasure = 0 := by
    apply le_bot_iff.mp
    exact (hl timeMeasure _ hp v hv.1).trans ((mul_le_mul_right hm _).trans_eq (mul_zero _))
  have ha : ∀ᵐ t ∂timeMeasure, 0 ≤ t := ae_restrict_mem measurableSet_Ici
  filter_upwards [ha,he,(eLpNorm_eq_zero_iff hp.ne').mp hz] with t ht he' hv'
  rw [hv',Pi.zero_apply] at he'
  apply Lp.ext
  exact (hu.sections.2 t ht).symm.trans (he'.symm.trans
    ((Lp.coeFn_zero _ _ _).trans (Lp.coeFn_zero _ _ _).symm))

theorem ForwardSolution.zero (hu : ForwardSolution p h₂ h₃ C ε hf hfc hg hgc u U V)
    (h : f = 0) (h' : g = 0) (t : ℝ) (ht : 0 ≤ t) :
    U t = 0 ∧ V t = 0 ∧ ∀ᵐ x ∂volume, u (t,x) = 0 := by
  have hU : EqOn U 0 (Ici 0) := by
    intro r hr
    have hT : 0 < r+1 := lt_of_le_of_lt hr (lt_add_one r)
    exact same_curve hT (hu.continuous.mono Icc_subset_Ici_self) continuousOn_const
      (ae_mono (closedTime_forward le_rfl) (hu.zero_ae h h'))
      (show r ∈ Icc 0 (r+1) from ⟨hr,(lt_add_one r).le⟩)
  refine ⟨hU ht,?_,?_⟩
  · have hd := (halfLineTrace hu.trace).physical_deriv (ten_s_pos p h₂ h₃).le
      (show t ∈ Ici (0:ℝ) from ht)
    have hz : HasDerivWithinAt U 0 (Ici 0) t :=
      (hasDerivWithinAt_const t (Ici 0) (0 : L2 10)).congr (fun _ hx ↦ hU hx) (hU ht)
    have hd' := uniqueDiffOn_Ici 0 t ht
    exact (hd.derivWithin hd').symm.trans (hz.derivWithin hd')
  have he := hu.sections.2 t ht
  rw [hU ht,Pi.zero_apply] at he
  filter_upwards [he,Lp.coeFn_zero ℂ 2 (volume : Measure (Space 10))] with x hx hx'
  exact Complex.ofReal_eq_zero.mp (hx.trans hx')

end Strauss.Ten
