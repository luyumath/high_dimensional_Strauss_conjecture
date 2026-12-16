module

public import Strauss.Ten.StrongBall
public import Strauss.Ten.RealClosed

/-! The real ball of 5.A10, as a complete metric space with the weaker distance. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

def tenTime (p : ℝ) (_h₂ : 2 ≤ p) := ENNReal.ofReal p

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3) {M : ℝ}

instance fact_tenTime : Fact (1 ≤ tenTime p h₂) := ⟨one_le_two.trans (time_two_le p h₂)⟩

theorem tenTime_ne_top : tenTime p h₂ ≠ ⊤ := ENNReal.ofReal_ne_top

abbrev LowerPath := Lp (TenPoint p h₂ h₃) (tenTime p h₂) forwardTime

def iterBall (M : ℝ) : Set (LowerPath p h₂ h₃) :=
  {v | realPath (⇑v) forwardTime} ∩
    strongBall (ten_s_pos p h₂ h₃) (eRho0_ne_top p h₂ h₃) 10 (tenTime p h₂) forwardTime M

abbrev TenBall (M : ℝ) := ↥(iterBall p h₂ h₃ M)

theorem tenBall_closed (hM : 0 ≤ M) : IsClosed (iterBall p h₂ h₃ M) :=
  (isClosed_realPath _ _ _).inter
    (strongBall_closed _ _ 10 (tenTime_ne_top p h₂) forwardTime hM)

theorem completeTenBall (hM : 0 ≤ M) : CompleteSpace (TenBall p h₂ h₃ M) :=
  (tenBall_closed p h₂ h₃ hM).completeSpace_coe

theorem mem_iterBall (hM : 0 ≤ M) (v : LowerPath p h₂ h₃) :
    v ∈ iterBall p h₂ h₃ M ↔ realPath (⇑v) forwardTime ∧
      pathSize p h₂ h₃ v forwardTime ≤ ENNReal.ofReal M :=
  and_congr_right fun _ ↦ mem_strongBall _ _ hM v

theorem zero_mem_iterBall (hM : 0 ≤ M) : (0 : LowerPath p h₂ h₃) ∈ iterBall p h₂ h₃ M := by
  refine ⟨realPath_congr (realPath_zero _ _) (Lp.coeFn_zero _ _ _).symm,0,?_,?_⟩
  · exact norm_zero.trans_le hM
  · exact ContinuousLinearMap.map_zero (timeDown (ten_s_pos p h₂ h₃) (eRho0_ne_top p h₂ h₃) 10 (tenTime p h₂) forwardTime)

def ballZero (hM : 0 ≤ M) : TenBall p h₂ h₃ M := ⟨0,zero_mem_iterBall p h₂ h₃ hM⟩

theorem ball_real (v : TenBall p h₂ h₃ M) : realPath (⇑v.val) forwardTime := v.property.1

theorem ball_size (hM : 0 ≤ M) (v : TenBall p h₂ h₃ M) :
    pathSize p h₂ h₃ v.val forwardTime ≤ ENNReal.ofReal M :=
  ((mem_iterBall p h₂ h₃ hM v.val).mp v.property).2

theorem ball_besov (hM : 0 ≤ M) (v : TenBall p h₂ h₃ M) :
    InTenBesov p h₂ h₃ v.val forwardTime :=
  ⟨Lp.aestronglyMeasurable v.val,ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (ball_size p h₂ h₃ hM v)⟩

theorem ball_edist (v w : TenBall p h₂ h₃ M) :
    edist v w = eLpNorm (⇑v.val - ⇑w.val) (ENNReal.ofReal p) forwardTime :=
  Lp.edist_def v.val w.val

theorem ball_dist (v w : TenBall p h₂ h₃ M) :
    dist v w = ‖v.val - w.val‖ := by rw [Subtype.dist_eq,dist_eq_norm]

theorem ball_radius_zero (v : TenBall p h₂ h₃ 0) : v.val = 0 := by
  obtain ⟨z,hz,he⟩ := v.property.2
  have h : z = 0 := norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))
  rw [← he,h,ContinuousLinearMap.map_zero]

end Strauss.Ten
