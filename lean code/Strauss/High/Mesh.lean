module

public import Strauss.High.Comparison
public import Strauss.Parameters
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One spatial radius for all retained cylinders, (patchmesh) and (patchsize). -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace Strauss.High.Grid

variable {n : ℕ} {L R : ℝ}

theorem radius {a A B σ δ γ : ℝ} (ha : 0 < a) (hL : 0 < L)
    (hA : 0 < A) (hB : 0 ≤ B) (hσ : 0 < σ) (hδ : 0 < δ) (hγ : 0 < γ) :
    ∃ R : ℝ, 0 < R ∧ R ≤ L ∧ R ≤ σ ∧ A * R ^ a ≤ δ ∧ R^2 / L^2 + B * R^2 ≤ γ :=
  let c : ℝ := 1 / L^2 + B
  have hc : 0 < c := add_pos_of_pos_of_nonneg (by positivity) hB
  let R := min (min L σ) (min ((δ / A) ^ a⁻¹) ((γ / c) ^ (2 : ℝ)⁻¹))
  have hr : 0 < R := by unfold R; positivity
  have h₁ : R ≤ min L σ := min_le_left _ _
  have h₂ : R ≤ min ((δ / A) ^ a⁻¹) ((γ / c) ^ (2 : ℝ)⁻¹) := min_le_right _ _
  have h₃ := (Real.le_rpow_inv_iff_of_pos hr.le (div_pos hδ hA).le ha).mp
    (h₂.trans (min_le_left _ _))
  have h₄ := (Real.le_rpow_inv_iff_of_pos hr.le (div_pos hγ hc).le
    (by norm_num : 0 < (2 : ℝ))).mp (h₂.trans (min_le_right _ _))
  have h₅ : R^2 * c ≤ γ := (le_div_iff₀ hc).mp ((Real.rpow_two R).symm.trans_le h₄)
  ⟨R, hr, h₁.trans (min_le_left _ _), h₁.trans (min_le_right _ _),
   (mul_comm _ _).trans_le ((le_div_iff₀ hA).mp h₃),
   (show R^2 / L^2 + B * R^2 = R^2 * c by unfold c; ring).trans_le h₅⟩

/-- E and |w| are needed only at positive times. The finite family, the common
radius and all the minima are fixed before any time slice or sub-ball is chosen. -/
theorem mesh {F : Set (ℝ × Space n)} {E w : ℝ × Space n → ℝ} {p σ δ γ : ℝ}
    (hp : 1 < p) (hσ : 0 < σ) (hδ : 0 < δ) (hγ : 0 < γ) (hγ' : γ < 1)
    (hF : IsCompact F) (hne : F.Nonempty) (hpos : F ⊆ positive E)
    (hE : ContinuousOn E {y | 0 < y.1}) (hw : ContinuousOn w {y | 0 < y.1}) :
    ∃ (U : Set (ℝ × Space n)) (L R M : ℝ) (s : Finset (Index n)),
      IsCompact U ∧ F ⊆ U ∧ U ⊆ positive E ∧ IsGreatest ((fun y => |w y|) '' U) M ∧
      0 ≤ M ∧ 0 < L ∧ 0 < R ∧ R ≤ L ∧ R ≤ σ ∧
      R^2 / L^2 + M^(p-1) * R^2 ≤ γ ∧ M^(p-1) * R^2 ≤ 1 ∧
      (s : Set (Index n)) = selected F L R ∧
      ∀ i ∈ s, cylinder L R i ⊆ U ∧ 0 < xi E L R i ∧
        xi E L R i * R^(alpha p hp + 2) ≤ δ ∧
        ∀ y ∈ cylinder L R i, xi E L R i ≤ E y ∧ E y ≤ 2 * xi E L R i ∧ |w y| ≤ M := by
  obtain ⟨U,hu,hfu,hue,L,hL,hc⟩ := comparison hF hne hpos hE
  have hU := hne.mono hfu
  have ht : U ⊆ {y | 0 < y.1} := fun _ hy => (hue hy).1
  obtain ⟨M,hM⟩ := (hu.image_of_continuousOn
    (hw.mono ht).abs).exists_isGreatest (hU.image _)
  have hm : 0 ≤ M := by
    obtain ⟨y,_,rfl⟩ := hM.1
    exact abs_nonneg _
  obtain ⟨A,hA⟩ := (hu.image_of_continuousOn (hE.mono ht)).exists_isGreatest (hU.image E)
  have ha : 0 < A := by
    obtain ⟨y,hy,rfl⟩ := hA.1
    exact (hue hy).2
  have hα : 0 < alpha p hp + 2 := add_pos (div_pos (by norm_num) (sub_pos.mpr hp)) (by norm_num)
  obtain ⟨R,hr,hRL,hRσ,hd,hg⟩ := radius hα hL ha (Real.rpow_nonneg hm (p-1)) hσ hδ hγ
  have fin := finite_selected hF (fun _ hy => (hpos hy).1.le) hL hr
  have small : M^(p-1) * R^2 ≤ 1 :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ R^2 / L^2)).trans (hg.trans hγ'.le)
  refine ⟨U,L,R,M,fin.toFinset,hu,hfu,hue,hM,hm,hL,hr,hRL,hRσ,hg,small,
    fin.coe_toFinset,?_⟩
  intro i hi
  obtain ⟨sub,hξ,hAξ,hosc⟩ := hc R hr hRL i (fin.mem_toFinset.mp hi)
  exact ⟨sub,hξ,(mul_le_mul_of_nonneg_right (hA.2 hAξ) (by positivity)).trans hd,
    fun y hy => ⟨(hosc y hy).1,(hosc y hy).2,hM.2 (mem_image_of_mem _ (sub hy))⟩⟩

end Strauss.High.Grid
end
