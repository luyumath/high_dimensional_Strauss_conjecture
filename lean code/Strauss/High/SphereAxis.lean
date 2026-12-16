module

public import Strauss.High.CapSliceBound
public import PaperLib.MeasureTheory.Integral.FunkHeckeSlice
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sphere integral in the variable v = 1 − ⟪e,ω⟫, including x = 0. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open scoped RealInnerProductSpace
variable {n : ℕ} {μ k P Y N r t R v D A C : ℝ}
variable {x : Space n}

theorem polar_axis (hn : 0 < n) (x : Space n) :
    ∃ e : sphere (0 : Space n) 1, ‖x‖ • (e : Space n) = x := by
  by_cases hx : x = 0
  · let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    obtain ⟨e,he⟩ := (NormedSpace.sphere_nonempty (x := (0 : Space n))).mpr
      (show (0:ℝ) ≤ 1 by norm_num)
    exact ⟨⟨e,he⟩,by simp [hx]⟩
  exact ⟨⟨NormedSpace.normalize x,mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hx)⟩,
    NormedSpace.norm_smul_normalize x⟩

theorem cap_change (n : ℕ) (F : ℝ → ℝ) :
    (∫ s in (-1:ℝ)..1, F (1-s)*(1-s^2)^(((n:ℝ)-3)/2)) =
      ∫ v in Ioc (0:ℝ) 2, F v*(v*(2-v))^(m n-1) := by
  let G := fun v : ℝ => F v*(v*(2-v))^(m n-1)
  have he : (fun s : ℝ => F (1-s)*(1-s^2)^(((n:ℝ)-3)/2)) = fun s => G (1-s) := by
    funext s
    dsimp only [G]
    rw [show (1-s)*(2-(1-s)) = 1-s^2 by ring,
      show m n - 1 = ((n:ℝ)-3)/2 by unfold m; ring]
  rw [he, intervalIntegral.integral_comp_sub_left G 1, sub_self,
    show (1:ℝ)-(-1) = 2 by norm_num, intervalIntegral.integral_of_le (by norm_num)]

theorem sphere_slice (hn : 2 ≤ n) (e : sphere (0 : Space n) 1) {F : ℝ → ℝ}
    (hc : ContinuousOn F (Icc 0 2)) :
    (∫ y : sphere (0 : Space n) 1, F (1-⟪(e : Space n),(y : Space n)⟫)
      ∂(volume : Measure (Space n)).toSphere) =
      (volume : Measure (Space (n-1))).toSphere.real univ *
        ∫ v in Ioc (0:ℝ) 2, F v*(v*(2-v))^(m n-1) := by
  have hc' : ContinuousOn (fun s => F (1-s)) (Icc (-1:ℝ) 1) := by
    refine hc.comp (continuous_const.sub continuous_id).continuousOn ?_
    intro s hs
    rcases hs with ⟨h₁,h₂⟩
    exact ⟨by change 0 ≤ 1-s; linarith, by change 1-s ≤ 2; linarith⟩
  exact (integral_toSphere_inner_of_continuousOn hn e hc').trans
    (congrArg (fun z => (volume : Measure (Space (n-1))).toSphere.real univ * z)
      (cap_change n F))

end Strauss.High.Grid
end
