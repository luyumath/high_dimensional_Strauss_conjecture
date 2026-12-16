module

public import Strauss.Free.EnergyData
public import Strauss.Ten.RealClosed
public import Strauss.Ten.LinearSum

/-! Preservation of real-valuedness by the free wave and by the retarded integral. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {t : ℝ} {μ : Measure ℝ}

theorem embed_aeReal (h : RealL2 n) : AEReal (⇑(embed h)) := by
  unfold embed
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL h] with x hx
  rw [hx]
  exact Complex.ofReal_im _

theorem embed_project_eq {h : L2 n} (hh : AEReal (⇑h)) : embed (projectReal h) = h := by
  apply Lp.ext
  unfold embed projectReal
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (Complex.reCLM.compLpL 2 volume h),
    Complex.reCLM.coeFn_compLpL h,hh] with x hx hy hz
  rw [hx,hy]
  exact Complex.ext rfl hz.symm

theorem wave_aeReal {h k : L2 n} (ht : 0 ≤ t) (hh : AEReal (⇑h)) (hk : AEReal (⇑k)) :
    AEReal (⇑(wave t h k)) := by
  have hw := embed_aeReal (realEvolution t (projectReal h) (projectReal k))
  rwa [embed_realEvolution ht,embed_project_eq hh,embed_project_eq hk] at hw

theorem integral_aeReal {F : ℝ → L2 n} (hF : Integrable F μ)
    (hr : ∀ᵐ t ∂μ, AEReal (⇑(F t))) : AEReal (⇑(∫ t, F t ∂μ)) := by
  have he : embed (projectReal (∫ t, F t ∂μ)) = ∫ t, F t ∂μ := by
    rw [← projectReal.integral_comp_comm hF,← embed.integral_comp_comm
      (projectReal.integrable_comp hF)]
    exact integral_congr_ae (hr.mono fun _ ht ↦ embed_project_eq ht)
  exact he ▸ embed_aeReal (projectReal (∫ t, F t ∂μ))

theorem duhamel_aeReal {F : ℝ → L2 n} (hF : Integrable F forwardTime)
    (hr : ∀ᵐ τ ∂forwardTime, AEReal (⇑(F τ))) (ht : 0 ≤ t) : AEReal (⇑(duhamel F t)) := by
  rw [duhamel_retarded F ht]
  apply integral_aeReal (retardedWave_integrable hF ht)
  filter_upwards [hr] with τ hτ
  unfold retardedWave
  split
  · exact wave_aeReal (sub_nonneg.mpr ‹τ ≤ t›) (AEReal_zero n 2) hτ
  · exact AEReal_zero n 2

theorem linearField_real {h k : L2 10} {F : ℝ → L2 10} (hh : AEReal (⇑h)) (hk : AEReal (⇑k))
    (hF : Integrable F forwardTime) (hr : realPath F forwardTime) :
    realPath (linearField h k F) forwardTime := by
  rw [linearField_eq]
  exact ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦
    AEReal_add (wave_aeReal ht hh hk) (duhamel_aeReal hF hr ht)

end Strauss.Ten
