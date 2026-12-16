module

public import Strauss.Ten.StepBound

/-! Lemma 5.A5(3). A bound for almost every base point, independent of the splitting point. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {s μ p : ℝ} {m : ℕ} {w : ℝ → ℝ}

def stepConst (s p μ : ℝ) : ℝ :=
  earlyConst s p + lateConst s μ + errorConst p ^ 2 * 5

theorem stepConst_pos (hs : 0 < s) (hs' : s < 4) (hμ : s < 2*μ) (hμs : μ < s) (p : ℝ) :
    0 < stepConst s p μ := by
  have ha := earlyConst_pos hs' p
  have hb := lateConst_pos hs hμ hμs
  unfold stepConst
  positivity

theorem stepMass_ae (hs : 0 < s) (hs' : s < 4) (hμ : s < 2*μ) (hμ₁ : 1 < μ)
    (hμs : μ < s) (hp : μ < p) (hm₁ : 1 ≤ m) (hm : m ≤ 3)
    (hw : ContDiff ℝ ∞ w) (ht : ∀ y, |w y| ≤ 1) :
    ∀ᵐ x ∂volume, stepMass s (Ioi 0) (fourthStep p w x) ≤
      ENNReal.ofReal (stepConst s p μ) * pointCharge s (2*(s-μ)) m w x := by
  have ha := earlyConst_pos hs' p
  have hb := lateConst_pos hs hμ hμs
  filter_upwards [ae_flat_or_nonzero m hw] with x hx
  rcases hx with hflat | ⟨hA,hex⟩
  · exact (stepMass_flat s (2*(s-μ)) (hμ₁.trans hp) hw ht hflat).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (ha.le.trans
        (le_add_of_nonneg_right hb.le)))) le_rfl)
  obtain ⟨R,hR,hbnd,j,hj,hj₀,hr,_,_⟩ := jetRadius hA (jetSize_nonneg w x) hex
  obtain ⟨hq,hv⟩ := radius_bounds hs hμ hp (ht x) hA hj hj₀ hr
  have hl := stepMass_early hs' (hμ₁.trans hp) hm hw ht hA hR hbnd (hq.trans hv)
  have hg := stepMass_late hs hμ hμ₁ hμs hp hm₁ hm hw ht hR hbnd hv
  rw [stepMass_split _ _ hR.le]
  exact (scaled_sum_bound ha.le hb.le hl hg).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_right (by positivity : 0 ≤ errorConst p ^ 2 * 5))) le_rfl)

theorem scalar_orders (hs : 2 ≤ s) (hs' : s < 4) :
    2 ≤ ⌊s⌋₊ ∧ ⌊s⌋₊ ≤ 3 ∧ (⌊s⌋₊ : ℝ) ≤ s := by
  have hs₀ : 0 ≤ s := by linarith
  refine ⟨Nat.le_floor (by simpa using hs), ?_, Nat.floor_le hs₀⟩
  have h : ⌊s⌋₊ < 4 := (Nat.floor_lt hs₀).mpr (by simpa using hs')
  omega

end Strauss.Ten
