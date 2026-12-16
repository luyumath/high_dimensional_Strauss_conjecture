module

public import Strauss.Ten.BallMap
public import Strauss.Ten.BallDiff
public import Mathlib.Topology.MetricSpace.Contracting

/-! The fixed point in (5.17) and the sequence from zero used to propagate support. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open scoped NNReal

namespace Strauss.Ten
open Strauss.Free

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)
variable {M : ℝ} {h k : L2 10}

theorem half_coercion : ENNReal.ofReal (1/2) = ((1/2 : ℝ≥0) : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos two_pos,ENNReal.coe_div (by norm_num)]
  norm_num

theorem ball_contraction (hM : 0 ≤ M) (hm : M ≤ tenLimit p h₂ h₃)
    {A : TenBall p h₂ h₃ M → TenBall p h₂ h₃ M} (hA : IsBallMap p h₂ h₃ h k A) :
    ContractingWith (1/2 : ℝ≥0) A := by
  refine ⟨by norm_num,fun v w ↦ ?_⟩
  rw [ball_edist p h₂ h₃ (A v) (A w)]
  have hd := iteration_difference p h₂ h₃ hM v w (Lp.aestronglyMeasurable (A v).val)
    (Lp.aestronglyMeasurable (A w).val) (hA v) (hA w)
  exact hd.trans (mul_le_mul_left
    ((ENNReal.ofReal_le_ofReal (ten_radius_bounds p h₂ h₃ hM hm).2).trans_eq half_coercion) _)

theorem ten_fixedPoint (hh : MemHs (s p h₂ h₃+1) h) (hk : MemHs (s p h₂ h₃) k)
    (hr : AEReal (⇑h)) (hr' : AEReal (⇑k)) (hM : 0 ≤ M) (hm : M ≤ tenLimit p h₂ h₃)
    (hd : ENNReal.ofReal (tenC₀ p h₂ h₃) *
      (eHsNorm (s p h₂ h₃+1) h + eHsNorm (s p h₂ h₃) k) = ENNReal.ofReal (M/2)) :
    ∃ (A : TenBall p h₂ h₃ M → TenBall p h₂ h₃ M) (u : TenBall p h₂ h₃ M),
      IsBallMap p h₂ h₃ h k A ∧ Function.IsFixedPt A u ∧
      Tendsto (fun j : ℕ ↦ A^[j] (ballZero p h₂ h₃ hM)) atTop (𝓝 u) ∧
      Represents forwardTime u.val (iterateField p h₂ h₃ h k u.val) ∧
      pathSize p h₂ h₃ u.val forwardTime ≤ ENNReal.ofReal M := by
  let _ := completeTenBall p h₂ h₃ hM
  obtain ⟨A,hA⟩ := exists_ballMap p h₂ h₃ hh hk hr hr' hM hm hd
  have hc := ball_contraction p h₂ h₃ hM hm hA
  obtain ⟨u,hu,ht,_⟩ := hc.exists_fixedPoint (ballZero p h₂ h₃ hM) (edist_ne_top _ _)
  refine ⟨A,u,hA,hu,ht,?_,ball_size p h₂ h₃ hM u⟩
  have he := hA u
  rwa [hu.eq] at he

end Strauss.Ten
