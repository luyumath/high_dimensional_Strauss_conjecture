module

public import Strauss.Ten.PicardCone

/-! The moving exterior is closed under convergence in the weaker iteration metric. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {R : ℝ}

theorem radius_limit {u : ℕ → SpatialLp n r} {v : SpatialLp n r}
    (hu : Tendsto u atTop (𝓝 v)) (hs : ∀ j, InRadius R (⇑(u j))) :
    InRadius R (⇑v) := by
  rw [← exterior_eq_zero]
  have he := (exterior (n := n) (p := r) R).continuous.continuousAt.tendsto.comp hu
  exact tendsto_nhds_unique he (tendsto_const_nhds.congr'
    (.of_forall fun j ↦ (exterior_eq_zero.mpr (hs j)).symm))

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)
variable {M : ℝ} {h k : L2 10}

variable {hM : 0 ≤ M} {u : TenBall p h₂ h₃ M}

theorem cone_limit {w : ℕ → TenBall p h₂ h₃ M} (hw : Tendsto w atTop (𝓝 u))
    (hs : ∀ j, InCone p h₂ h₃ R (w j).val) : InCone p h₂ h₃ R u.val := by
  have hw' : Tendsto (fun j ↦ (w j).val) atTop (𝓝 u.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp hw
  obtain ⟨a,_,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hw').exists_seq_tendsto_ae
  have h : ∀ᵐ t ∂forwardTime, ∀ j, InRadius (R+t) (⇑((w j).val t)) := ae_all_iff.mpr hs
  filter_upwards [ha,h] with t ht ht'
  exact radius_limit ht (fun j ↦ ht' (a j))

theorem picard_limit_cone (hR : 0 < R) (hh : InRadius R (⇑h)) (hk : InRadius R (⇑k))
    (hu : IsPicardLimit p h₂ h₃ h k hM u) :
    InCone p h₂ h₃ R u.val ∧
    ∀ᵐ t ∂forwardTime, InRadius (R+t) (⇑(iterateField p h₂ h₃ h k u.val t)) := by
  obtain ⟨A,hA,hfix,ht⟩ := hu
  have hc := cone_limit p h₂ h₃ ht (picard_cone p h₂ h₃ hR hh hk hM hA)
  have he := hA u
  rw [hfix.eq] at he
  exact ⟨hc,(hc.and he).mono fun _ hx ↦ hx.1.congr hx.2⟩

end Strauss.Ten
