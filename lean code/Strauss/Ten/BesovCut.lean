module

public import Strauss.Ten.BesovFourth

/-! Simultaneous spatial cutoffs for two norms of the same distribution. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {r q : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)] {σ τ : ℝ}

theorem lpBesov_add_le (σ : ℝ) (ht : r ≠ ⊤) (u v : SpatialLp n r) :
    lpBesov σ ht (u+v) ≤ lpBesov σ ht u + lpBesov σ ht v := by
  unfold lpBesov eFreqNorm
  refine le_trans (ENNReal.lqNorm_mono ?_) (ENNReal.lqNorm_add_le ENNReal.one_lt_two.le _ _)
  intro j
  dsimp only
  rw [map_add, ← mul_add]
  exact mul_le_mul_right (eNorm_add_le _ _) _

theorem lpBesov_sub_rev (σ : ℝ) (ht : r ≠ ⊤) (u v : SpatialLp n r) :
    lpBesov σ ht (u-v) = lpBesov σ ht (v-u) := by
  unfold lpBesov
  apply congrArg (eFreqNorm σ)
  funext j
  rw [map_sub, map_sub, eNorm_sub_rev]

theorem lpBesov_sub_triangle (σ : ℝ) (ht : r ≠ ⊤) (u v w : SpatialLp n r) :
    lpBesov σ ht (u-w) ≤ lpBesov σ ht (u-v) + lpBesov σ ht (v-w) := by
  simpa only [sub_add_sub_cancel] using lpBesov_add_le σ ht (u-v) (v-w)

theorem tendsto_besov_of_biharmonic (hs : σ < 4) (ht : r ≠ ⊤)
    {f g : ℕ → SpatialLp n r} (hf : Tendsto f atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 0))
    (he : ∀ i, Δ (Δ (f i : 𝓢'(Space n, ℂ))) = (g i : 𝓢'(Space n, ℂ))) :
    Tendsto (fun i ↦ lpBesov σ ht (f i)) atTop (𝓝 0) := by
  have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (kernelBound n)) hf.eNorm
    (Or.inr ENNReal.ofReal_ne_top)
  have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (annulusBound n)) hg.eNorm
    (Or.inr ENNReal.ofReal_ne_top)
  have h := h1.add (ENNReal.Tendsto.const_mul h2 (Or.inr (fourthTail_ne_top hs)))
  simp only [eNorm_zero, mul_zero, zero_add] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ bot_le) (fun i ↦ lpBesov_biharmonic σ ht (he i))

theorem tendsto_lowSum_cut (hs : σ < 4) (ht : r ≠ ⊤) {N : ℕ} {v : SpatialLp n r}
    {f : Space n → ℂ} (hf : ContDiff ℝ ∞ f) (hv : lowSum ht N v =ᵐ[volume] f) :
    Tendsto (fun R ↦ lpBesov σ ht (lowSum ht N v - (compactApprox R hf).toLp r volume))
      atTop (𝓝 0) := by
  obtain ⟨g,hg,hg'⟩ := compactApprox_laplacian_sq ht hf hv (lowSum_derivsLp ht N v)
  refine tendsto_besov_of_biharmonic hs ht ?_ hg' hg
  simp_rw [compactApprox_lp _ hf hv]
  simpa only [sub_self] using
    (tendsto_const_nhds (x := lowSum ht N v)).sub (tendsto_cutLp_zero ht (lowSum ht N v))

theorem exists_common_cut (hs : σ < 4) (hs' : τ < 4) (ht : r ≠ ⊤) (ht' : q ≠ ⊤)
    {v : SpatialLp n r} {u : SpatialLp n q} (hv : AEReal (⇑v))
    (h : (v : 𝓢'(Space n, ℂ)) = (u : 𝓢'(Space n, ℂ))) (N : ℕ) :
    ∃ (f : Space n → ℂ) (hf : ContDiff ℝ ∞ f) (R : ℕ),
      RealValued f ∧ lowSum ht N v =ᵐ[volume] f ∧ lowSum ht' N u =ᵐ[volume] f ∧
      lpBesov σ ht (lowSum ht N v - (compactApprox R hf).toLp r volume) < (2:ℝ≥0∞)⁻¹ ^ N ∧
      lpBesov τ ht' (lowSum ht' N u - (compactApprox R hf).toLp q volume) < (2:ℝ≥0∞)⁻¹ ^ N := by
  obtain ⟨f,hf,hr,ha,hb⟩ := lowSum_common ht ht' N hv h
  have hε : 0 < (2:ℝ≥0∞)⁻¹ ^ N := ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _
  obtain ⟨R,hR,hR'⟩ := (((tendsto_lowSum_cut hs ht hf ha).eventually_lt_const hε).and
    ((tendsto_lowSum_cut hs' ht' hf hb).eventually_lt_const hε)).exists
  exact ⟨f,hf,R,hr,ha,hb,hR,hR'⟩

end Strauss.Ten
