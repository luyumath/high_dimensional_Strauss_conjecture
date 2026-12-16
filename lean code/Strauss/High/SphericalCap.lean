module

public import Strauss.High.SphereAxis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From the axial formula to the angular bound for one frequency scale. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open scoped RealInnerProductSpace
variable {n : ℕ} {μ k P Y N r t R v D A C : ℝ}
variable {x : Space n}

def sphereCap (k N t : ℝ) (x : Space n) : ℝ :=
  ∫ y : sphere (0 : Space n) 1, (1+N*|t-⟪x,(y : Space n)⟫|)^(-k)
    ∂(volume : Measure (Space n)).toSphere

def sphereCapConstant (n : ℕ) (k : ℝ) : ℝ :=
  (volume : Measure (Space (n-1))).toSphere.real univ * (2^(m n-1)*capConstant (m n) k)

theorem sphereCapConstant_nonneg (n : ℕ) (k : ℝ) : 0 ≤ sphereCapConstant n k :=
  mul_nonneg measureReal_nonneg (mul_nonneg (by positivity) (capConstant_pos _ _).le)

theorem sphereCap_eq (hn : 2 ≤ n) (hN : 0 ≤ N) (x : Space n) :
    sphereCap k N t x =
      (volume : Measure (Space (n-1))).toSphere.real univ *
        ∫ v in Ioc (0:ℝ) 2, capSlice (m n) k N t ‖x‖ v := by
  obtain ⟨e,he⟩ := polar_axis (by omega) x
  let F := fun v : ℝ => (1+N*|t-‖x‖+‖x‖*v|)^(-k)
  have ha : Continuous (fun v => 1+N*|t-‖x‖+‖x‖*v|) :=
    continuous_const.add (continuous_const.mul
      (continuous_const.add (continuous_const.mul continuous_id)).abs)
  have hf : Continuous F := ha.rpow_const (fun _ => Or.inl (by positivity))
  refine Eq.trans ?_ (sphere_slice hn e hf.continuousOn)
  unfold sphereCap
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hdot : ⟪x,(y : Space n)⟫ = ‖x‖*⟪(e : Space n),(y : Space n)⟫ := by
    rw [← real_inner_smul_left, he]
  dsimp only [F]
  rw [hdot, show t-‖x‖+‖x‖*(1-⟪(e : Space n),(y : Space n)⟫) =
    t-‖x‖*⟪(e : Space n),(y : Space n)⟫ by ring]

theorem sphereCap_le (hn : 2 ≤ n) (hm : 1 ≤ m n) (hk : m n < k) (hN : 0 ≤ N)
    (hx : ‖x‖ ≤ t+R) :
    sphereCap k N t x ≤ sphereCapConstant n k *
      (if ‖x‖ ≤ t then (1+N*(t-‖x‖))^(m n-k)*(1+N*t)^(-m n)
       else (1+N*R)^k*(1+N*‖x‖)^(-m n)) := by
  rw [sphereCap_eq hn hN, sphereCapConstant, mul_assoc]
  exact mul_le_mul_of_nonneg_left (cap_slice_bound hm hk hN (norm_nonneg x) hx)
    measureReal_nonneg

end Strauss.High.Grid
end
