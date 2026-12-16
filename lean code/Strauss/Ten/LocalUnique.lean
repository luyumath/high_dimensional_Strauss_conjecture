module

public import Strauss.Ten.ShortUnique
public import Strauss.Ten.TimeGrid

/-! Uniqueness on every bounded interval and on the half-line, for the full local class of (5.17). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3) {μ ν : Measure ℝ}

variable {v w : TenPath p h₂ h₃}

variable {a b t T δ : ℝ} {h k : L2 10}

theorem finite_unique (hT : 0 < T) (hv : IsIntegralPath p h₂ h₃ h k v (closedTime 0 T))
    (hw : IsIntegralPath p h₂ h₃ h k w (closedTime 0 T)) : v =ᵐ[closedTime 0 T] w := by
  obtain ⟨δ,hδ,hs⟩ := exists_mass_threshold p h₂ h₃
  obtain ⟨ℓ,hl,hm⟩ := exists_short_length p h₂ h₃ hδ hv.1 hw.1
  exact time_grid_induction hT hl fun a b ha hb hd hpast ↦
    short_unique p h₂ h₃ hv hw ha hb hpast hδ hs (hm a b ha hb hd)

theorem pathForce_congr (he : v =ᵐ[μ] w) :
    pathForce p h₂ h₃ v =ᵐ[μ] pathForce p h₂ h₃ w :=
  he.mono fun _ ht ↦ congrArg (pointForce p h₂ h₃) ht

theorem field_eq_of_ae (h k : L2 10) (he : v =ᵐ[closedTime 0 T] w) :
    EqOn (iterateField p h₂ h₃ h k v) (iterateField p h₂ h₃ h k w) (Icc 0 T) := by
  intro t ht
  rw [integral_equation,integral_equation]
  congr 1
  apply duhamel_congr
  rw [uIoc_of_le ht.1]
  exact (ae_mono (Measure.restrict_mono
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl))
    (pathForce_congr p h₂ h₃ he)

def LocalIntegralPath (h k : L2 10) (v : TenPath p h₂ h₃) : Prop :=
  ∀ T : ℝ, 0 < T → IsIntegralPath p h₂ h₃ h k v (closedTime 0 T)

theorem local_of_global (hv : IsIntegralPath p h₂ h₃ h k v forwardTime) :
    LocalIntegralPath p h₂ h₃ h k v :=
  fun _ _ ↦ integral_path_mono p h₂ h₃ hv (closedTime_forward le_rfl)

theorem ae_forward_of_finite {P : ℝ → Prop}
    (hP : ∀ T : ℝ, 0 < T → ∀ᵐ t ∂closedTime 0 T, P t) : ∀ᵐ t ∂forwardTime, P t := by
  have hall : ∀ᵐ t ∂volume, ∀ N : ℕ, t ∈ Icc 0 ((N:ℝ)+1) → P t := by
    exact ae_all_iff.mpr fun N ↦ (ae_restrict_iff' measurableSet_Icc).mp
      (hP ((N:ℝ)+1) (by positivity))
  apply (ae_restrict_iff' measurableSet_Ici).mpr
  filter_upwards [hall] with t ht
  intro h
  obtain ⟨N,hN⟩ := exists_nat_gt t
  exact ht N ⟨h,hN.le.trans (le_add_of_nonneg_right zero_le_one)⟩

theorem local_unique (hv : LocalIntegralPath p h₂ h₃ h k v)
    (hw : LocalIntegralPath p h₂ h₃ h k w) :
    v =ᵐ[forwardTime] w ∧
    EqOn (iterateField p h₂ h₃ h k v) (iterateField p h₂ h₃ h k w) (Ici 0) := by
  have he (T : ℝ) (hT : 0 < T) :=
    finite_unique p h₂ h₃ hT (hv T hT) (hw T hT)
  refine ⟨ae_forward_of_finite (P := fun t ↦ v t = w t) he,?_⟩
  intro t ht
  obtain ⟨N,hN⟩ := exists_nat_gt t
  exact field_eq_of_ae p h₂ h₃ h k (he N (lt_of_le_of_lt ht hN)) ⟨ht,hN.le⟩

end Strauss.Ten
