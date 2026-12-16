module

public import Strauss.Ten.SmoothInitial
public import Strauss.Ten.ConeTime

/-! Right derivatives at zero and the conditional support conclusion for the prescribed data. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set Metric
open scoped ContDiff

namespace Strauss.Ten
open Strauss.Free

variable {f g : Space 10 → ℝ} {σ R t ε : ℝ}
variable {U V : ℝ → L2 10} {u : ℝ × Space 10 → ℝ}

theorem smoothInitial_radius (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hs : tsupport f ⊆ ball 0 R) (ε : ℝ) :
    InRadius R (⇑((ε:ℂ) • smoothInitial hf hfc)) := by
  filter_upwards [smoothInitial_scaled hf hfc ε] with x hx
  intro h
  have hn : x ∉ tsupport f := fun ha ↦ h.asymm (mem_ball_zero_iff.mp (hs ha))
  rw [hx,image_eq_zero_of_notMem_tsupport hn,mul_zero,Complex.ofReal_zero]

theorem RealSections.radius (hu : RealSections u U) (ht : 0 ≤ t)
    (hs : InRadius (R+t) (⇑(U t))) :
    ∀ᵐ x ∂volume, t+R < ‖x‖ → u (t,x) = 0 := by
  filter_upwards [hu.2 t ht,hs] with x he hx
  intro h
  rw [add_comm] at h
  exact Complex.ofReal_eq_zero.mp (he.trans (hx h))

theorem trace_right (hσ : 0 ≤ σ) (h : ∀ T > 0, HasTimeTrace σ U V (Icc 0 T)) :
    derivWithin U Strauss.time 0 = V 0 ∧
    derivWithin (fun t ↦ hsValue σ (U t)) Strauss.time 0 = hsValue σ (V 0) := by
  have hI : Icc (0:ℝ) 1 ∈ 𝓝[Strauss.time] 0 :=
    inter_mem_nhdsWithin (Ici 0) (Iic_mem_nhds zero_lt_one)
  have hd : UniqueDiffWithinAt ℝ Strauss.time 0 := uniqueDiffOn_Ici 0 0 le_rfl
  have h0 : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have ht := h 1 zero_lt_one
  exact ⟨((ht.physical_deriv hσ h0).mono_of_mem_nhdsWithin hI).derivWithin hd,
    ((ht.derivative 0 h0).mono_of_mem_nhdsWithin hI).derivWithin hd⟩

theorem initial_section (hu : RealSections u U)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (he : U 0 = (ε:ℂ) • smoothInitial hf hfc) :
    ∀ᵐ x ∂volume, u (0,x) = ε * f x := by
  have h := hu.2 0 le_rfl
  rw [he] at h
  filter_upwards [h,smoothInitial_scaled hf hfc ε] with x hx hy
  exact Complex.ofReal_injective (hx.trans hy)

end Strauss.Ten
