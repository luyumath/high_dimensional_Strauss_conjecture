module

public import Strauss.Ten.CurveRep
public import Strauss.Ten.LinearTrace

/-! Real sections at every forward time for the field in (5.17). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {U : ℝ → L2 n} {u : ℝ × Space n → ℝ}

def RealSections (u : ℝ × Space n → ℝ) (U : ℝ → L2 n) : Prop :=
  Measurable u ∧ ∀ t ≥ 0, (fun x ↦ (u (t,x) : ℂ)) =ᵐ[volume] ⇑(U t)

theorem real_sections (hc : ∀ T : ℝ, 0 < T → ContinuousOn U (Icc 0 T))
    (hr : ∀ t ≥ 0, AEReal (⇑(U t))) : ∃ u, RealSections u U := by
  have h : ContinuousOn U (Ici 0) := by
    intro t ht
    have ht' : t < t+1 := by linarith
    exact ((hc _ (lt_of_le_of_lt ht ht')) t ⟨ht,ht'.le⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ (Iic_mem_nhds ht'))
  obtain ⟨u,hu,he⟩ := curveRep (projectReal.continuous.comp_continuousOn h)
  refine ⟨u,hu,fun t ht ↦ ?_⟩
  have hi : ⇑(U t) =ᵐ[volume] (fun x ↦ (projectReal (U t) x : ℂ)) := by
    have hj := Complex.ofRealCLM.coeFn_compLpL (projectReal (U t))
    change ⇑(embed (projectReal (U t))) =ᵐ[volume] _ at hj
    rwa [embed_project_eq (hr t ht)] at hj
  filter_upwards [he t ht,hi] with x hx hy
  exact (congrArg Complex.ofReal hx).trans hy.symm

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)
variable {h k a b : L2 10} {v : TenPath p h₂ h₃}

theorem integral_sections (hh : MemHs (s p h₂ h₃+1) h) (hk : MemHs (s p h₂ h₃) k)
    (ha : MemHs (s p h₂ h₃) a) (he : HasLap h a)
    (hr : AEReal (⇑h)) (hr' : AEReal (⇑k)) (hv : IsIntegralPath p h₂ h₃ h k v forwardTime) :
    ∃ u, RealSections u (iterateField p h₂ h₃ h k v) :=
  real_sections (fun _ hT ↦ (integral_timeTrace p h₂ h₃ hh hk ha he hv hT).space_continuous
    (ten_s_pos p h₂ h₃).le) (fun _ ht ↦ integral_field_real p h₂ h₃ hr hr' hv ht)

end Strauss.Ten
