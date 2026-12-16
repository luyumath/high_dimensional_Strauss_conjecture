module

public import Strauss.Ten.ConeTest
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! From spacetime support of the limit to the support of every time slice in §5.3(4). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set
open scoped ContDiff

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {R t : ℝ} {U : ℝ → L2 n}

theorem cone_every_time (hu : ∀ T > 0, ContinuousOn U (Icc 0 T))
    (hs : ∀ᵐ r ∂forwardTime, InRadius (R+r) (⇑(U r))) (ht : 0 ≤ t) :
    InRadius (R+t) (⇑(U t)) := by
  have ho : IsOpen {x : Space n | R+t < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hi := ((Lp.memLp (U t)).locallyIntegrable (by norm_num)).locallyIntegrableOn
    {x : Space n | R+t < ‖x‖}
  apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi
  intro φ hφ hc hK
  obtain ⟨T,hT,hE⟩ := exterior_test_slab hc hK
  have hT' := ht.trans_lt hT
  have he : (fun r ↦ ∫ x, φ x • U r x) =ᵐ[closedTime 0 T] (fun _ ↦ (0:ℂ)) := by
    have hm : ∀ᵐ r ∂closedTime 0 T, r ∈ Icc 0 T := ae_restrict_mem measurableSet_Icc
    filter_upwards [ae_mono (closedTime_forward le_rfl) hs,hm] with r hr hr'
    exact spatial_test_zero hr (hE r hr')
  exact same_curve hT' (spatial_test_continuous hφ hc (hu T hT')) continuousOn_const
    he (show t ∈ Icc 0 T from ⟨ht,hT.le⟩)

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)
variable {M : ℝ} {h k : L2 10}

theorem picard_radius (hR : 0 < R) (hh : InRadius R (⇑h)) (hk : InRadius R (⇑k))
    {hM : 0 ≤ M} {u : TenBall p h₂ h₃ M} (hu : IsPicardLimit p h₂ h₃ h k hM u)
    (ht : 0 ≤ t) : InRadius (R+t) (⇑(iterateField p h₂ h₃ h k u.val t)) := by
  have he := (picard_limit_cone p h₂ h₃ hR hh hk hu).2
  apply cone_every_time _ he ht
  intro T hT
  have hf := (ten_force p h₂ h₃ (ball_besov p h₂ h₃ hM u) (ball_real p h₂ h₃ u)).1
  have hd := duhamel_timeTrace (ten_s_pos p h₂ h₃).le hT (hf.restrict_time T)
  rw [iterateField,linearField_eq]
  exact (continuous_wave_L2 h k).continuousOn.add (hd.space_continuous (ten_s_pos p h₂ h₃).le)

end Strauss.Ten
