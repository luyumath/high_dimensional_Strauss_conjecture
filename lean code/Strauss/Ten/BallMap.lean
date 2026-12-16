module

public import Strauss.Ten.Iteration

/-! Realization of the iteration as a self-map of the closed real ball. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)
variable {M : ℝ} {h k : L2 10}

theorem ten_radius_bounds (hM : 0 ≤ M) (hm : M ≤ tenLimit p h₂ h₃) :
    tenC₀ p h₂ h₃ * tenC₁ p h₂ h₃ * M ^ (p-1) ≤ 1/2 ∧
    tenC₀ p h₂ h₃ * tenC₂ p h₂ h₃ * (2*M) ^ (p-1) ≤ 1/2 :=
  contraction_radius_bounds (one_lt_two.trans_le h₂) (tenC₀_pos p h₂ h₃)
    (tenC₁_pos p h₂ h₃) (tenC₂_pos p h₂ h₃) hM hm

theorem ball_of_path {u : TenPath p h₂ h₃} {U : ℝ → L2 10}
    (hM : 0 ≤ M) (hu : InTenBesov p h₂ h₃ u forwardTime) (hr : realPath u forwardTime)
    (huM : pathSize p h₂ h₃ u forwardTime ≤ ENNReal.ofReal M) (he : Represents forwardTime u U) :
    ∃ w : TenBall p h₂ h₃ M, Represents forwardTime w.val U := by
  have hL := ten_path_memLp p h₂ h₃ hu
  let w : LowerPath p h₂ h₃ := hL.toLp u
  have hw : ⇑w =ᵐ[forwardTime] u := hL.coeFn_toLp
  have hB : w ∈ iterBall p h₂ h₃ M :=
    (mem_iterBall p h₂ h₃ hM w).mpr ⟨realPath_congr hr hw.symm,
      (timeBesov_congr hw _ _ _).trans_le huM⟩
  refine ⟨⟨w,hB⟩,?_⟩
  change Represents forwardTime w U
  filter_upwards [hw,he] with t ht ht'
  rwa [ht]

def IsBallMap (h k : L2 10) (A : TenBall p h₂ h₃ M → TenBall p h₂ h₃ M) : Prop :=
  ∀ v, Represents forwardTime (A v).val (iterateField p h₂ h₃ h k v.val)

theorem exists_ballMap (hh : MemHs (s p h₂ h₃+1) h) (hk : MemHs (s p h₂ h₃) k)
    (hr : AEReal (⇑h)) (hr' : AEReal (⇑k)) (hM : 0 ≤ M) (hm : M ≤ tenLimit p h₂ h₃)
    (hd : ENNReal.ofReal (tenC₀ p h₂ h₃) *
      (eHsNorm (s p h₂ h₃+1) h + eHsNorm (s p h₂ h₃) k) = ENNReal.ofReal (M/2)) :
    ∃ A : TenBall p h₂ h₃ M → TenBall p h₂ h₃ M, IsBallMap p h₂ h₃ h k A := by
  have hinv := radius_invariant (one_lt_two.trans_le h₂) hM (ten_radius_bounds p h₂ h₃ hM hm).1
  have step : ∀ v : TenBall p h₂ h₃ M, ∃ w : TenBall p h₂ h₃ M,
      Represents forwardTime w.val (iterateField p h₂ h₃ h k v.val) := by
    intro v
    have hv := ball_besov p h₂ h₃ hM v
    have hvr := ball_real p h₂ h₃ v
    obtain ⟨he,hreal,hu,_⟩ := iteration_result p h₂ h₃ hh hk hr hr' hv hvr
    have hb := iteration_estimate p h₂ h₃ hh hk hr hr' hM hd hv hvr (ball_size p h₂ h₃ hM v)
    exact ball_of_path p h₂ h₃ hM hu hreal (hb.trans (ENNReal.ofReal_le_ofReal hinv)) he
  exact Classical.axiomOfChoice step

end Strauss.Ten
