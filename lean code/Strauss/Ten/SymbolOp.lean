module

public import Strauss.Ten.TimeLift
public import Strauss.Ten.Vendor.TauCeti.MeasureTheory.Function.Lp.Norm
public import Strauss.Ten.Vendor.TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
public import Strauss.Ten.Vendor.PDE.Analysis.Calculus.StrongOperator

/-! Multiplication in weighted Fourier coordinates. Strong continuity uses pointwise convergence and a local uniform bound. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open scoped NNReal

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {m : Space n → ℂ} {B : ℝ}

def symbolOp (hm : MemLp m ⊤ volume) : L2 n →L[ℂ] L2 n :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ⊤ 2 2 (hm.toLp m)

theorem symbolOp_ae (hm : MemLp m ⊤ volume) (u : L2 n) :
    ⇑(symbolOp hm u) =ᵐ[volume] fun η ↦ m η * u η := by
  have h := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hm.toLp m) u
  exact h.trans (hm.coeFn_toLp.mono fun η he ↦ congrArg (· * u η) he)

theorem symbolOp_bound (hm : MemLp m ⊤ volume) (hb : ∀ η, ‖m η‖ ≤ B) :
    ‖symbolOp hm‖ ≤ B :=
  (symbolOp hm).opNorm_le_bound ((norm_nonneg _).trans (hb 0))
    fun u ↦ Lp.norm_le_mul_norm_of_ae_eq_smul (ψ := m) (.of_forall hb) (symbolOp_ae hm u)

variable {a : ℝ → Space n → ℂ} (ha : ∀ t, MemLp (a t) ⊤ volume)
    {b : ℝ → ℝ} (hc : ∀ η, Continuous fun t ↦ a t η)
    (hb : Continuous b) (h : ∀ t η, ‖a t η‖ ≤ b t)

include hc hb h

theorem symbolOp_continuous (u : L2 n) : Continuous (fun t ↦ symbolOp (ha t) u) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have hpos := (norm_nonneg _).trans (h t 0)
  let C : ℝ≥0 := ⟨b t + 1 + b t,by positivity⟩
  let f (s : ℝ) (η : Space n) := a s η * u η
  have hm (s : ℝ) : AEStronglyMeasurable (f s) volume :=
    (Lp.aestronglyMeasurable _).congr (symbolOp_ae (ha s) u)
  have hlocal := hb.continuousAt.eventually_lt continuousAt_const (lt_add_one (b t))
  have hd : ∀ᶠ s in 𝓝 t, ∀ᵐ η ∂volume, ‖f s η - f t η‖ₑ ≤ (C : ℝ≥0∞) * ‖u η‖ₑ := by
    filter_upwards [hlocal] with s hs
    exact .of_forall fun η ↦ by
      have hk : ‖f s η - f t η‖ ≤ (C:ℝ) * ‖u η‖ := by
        dsimp only [f]
        rw [← sub_mul,norm_mul]
        exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
          (add_le_add ((h s η).trans hs.le) (h t η))) (norm_nonneg _)
      simpa only [ENNReal.ofReal_mul (show (0:ℝ) ≤ C from C.2),
        ENNReal.ofReal_coe_nnreal,ofReal_norm] using ENNReal.ofReal_le_ofReal hk
  have hl : ∀ᵐ η ∂volume, Tendsto (fun s ↦ f s η) (𝓝 t) (𝓝 (f t η)) :=
    .of_forall fun η ↦ ((hc η).continuousAt.mul continuousAt_const)
  have H := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.ofNat_ne_top
    (f := f) (g := f t) (.of_forall hm) (Lp.memLp u) hd hl
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
  exact H.congr fun s ↦ eLpNorm_congr_ae
    ((symbolOp_ae (ha s) u).symm.sub (symbolOp_ae (ha t) u).symm)

theorem symbolOp_joint : Continuous (fun z : ℝ × L2 n ↦ symbolOp (ha z.1) z.2) := by
  refine PDE.Analysis.continuous_apply_prod_of_eventually_norm_le
    (L := fun t ↦ symbolOp (ha t)) (symbolOp_continuous ha hc hb h) fun t ↦ ⟨b t+1,?_⟩
  filter_upwards [hb.continuousAt.eventually_lt continuousAt_const (lt_add_one (b t))] with s hs
  exact (symbolOp_bound (ha s) (h s)).trans hs.le

end Strauss.Ten
