module

public import Strauss.High.Mesh
public import Strauss.High.WeightCylinder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choice of a time mesh subject to an additional upper bound. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {a b p L R M c C z σ δ r t A Ω : ℝ} {i : Index n}
variable {F K : Set (ℝ × Space n)} {E w W : ℝ × Space n → ℝ}
variable {u : SpacetimeTest n}

theorem comparison_below {d₀ : ℝ} (hd₀ : 0 < d₀) (hF : IsCompact F) (hne : F.Nonempty) (hpos : F ⊆ positive E)
    (hE : ContinuousOn E {y | 0 < y.1}) :
    ∃ U : Set (ℝ × Space n), IsCompact U ∧ F ⊆ U ∧ U ⊆ positive E ∧
      ∃ L : ℝ, 0 < L ∧ L ≤ d₀ ∧ ∀ R : ℝ, 0 < R → R ≤ L → ∀ i ∈ selected F L R,
        cylinder L R i ⊆ U ∧ 0 < xi E L R i ∧ xi E L R i ∈ E '' U ∧
        ∀ x ∈ cylinder L R i, xi E L R i ≤ E x ∧ E x ≤ 2 * xi E L R i := by
  obtain ⟨η,hη⟩ := (hF.image_of_continuousOn
    (hE.mono fun _ h => (hpos h).1)).exists_isLeast (hne.image E)
  have ηpos : 0 < η := by
    obtain ⟨y,hy,rfl⟩ := hη.1
    exact (hpos hy).2
  obtain ⟨d,hd,hdF⟩ := hF.exists_cthickening_subset_open (positive_open hE) hpos
  let U := Metric.cthickening d F
  have hu : IsCompact U := hF.cthickening
  have hfu : F ⊆ U := fun y hy =>
    Metric.mem_cthickening_of_dist_le y y d F hy (by simpa only [dist_self] using hd.le)
  have heu : ContinuousOn E U := hE.mono fun _ h => (hdF h).1
  obtain ⟨δ,hδ,hosc⟩ := Metric.uniformContinuousOn_iff.mp
    (hu.uniformContinuousOn_of_continuous heu) (η/2) (by positivity)
  let c := 3 + 2 * Real.sqrt n
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨L,hL,hmesh⟩ := exists_between (lt_min (div_pos (lt_min hd hδ) hc) hd₀)
  obtain ⟨hLc,hLd⟩ := lt_min_iff.mp hmesh
  have hsmall : c * L < min d δ := (mul_comm _ _).trans_lt ((lt_div_iff₀ hc).mp hLc)
  refine ⟨U,hu,hfu,hdF,L,hL,hLd.le,?_⟩
  intro R hR hRL i hi
  obtain ⟨y,hy,hy'⟩ := hit hL hi
  have hdiam {v w : ℝ × Space n} (hv : v ∈ cylinder L R i) (hw : w ∈ cylinder L R i) :=
    (cylinder_dist hL hR hRL hv hw).trans_lt hsmall
  have sub : cylinder L R i ⊆ U := fun x hx =>
    Metric.mem_cthickening_of_dist_le x y d F hy ((lt_min_iff.mp (hdiam hx hy')).1.le)
  obtain ⟨m,hm⟩ := ((cylinder_compact L R i).image_of_continuousOn
    (heu.mono sub)).exists_isLeast ⟨E y,y,hy',rfl⟩
  have eq : xi E L R i = m := hm.csInf_eq
  obtain ⟨v,hv,rfl⟩ := hm.1
  have osc (x) (hx : x ∈ cylinder L R i) : E x - E v < η / 2 :=
    ((le_abs_self _).trans_eq (Real.dist_eq (E x) (E v)).symm).trans_lt (hosc x (sub hx) v (sub hv) (lt_min_iff.mp (hdiam hx hv)).2)
  have hm' : η/2 ≤ E v := by linarith only [osc y hy', hη.2 (mem_image_of_mem E hy)]
  rw [eq]
  exact ⟨sub, (half_pos ηpos).trans_le hm', ⟨v, sub hv, rfl⟩, fun x hx =>
    ⟨hm.2 (mem_image_of_mem E hx), by linarith only [osc x hx,hm']⟩⟩

theorem mesh_below {d₀ γ : ℝ} (hd₀ : 0 < d₀)
    (hp : 1 < p) (hσ : 0 < σ) (hδ : 0 < δ) (hγ : 0 < γ) (hγ' : γ < 1)
    (hF : IsCompact F) (hne : F.Nonempty) (hpos : F ⊆ positive E)
    (hE : ContinuousOn E {y | 0 < y.1}) (hw : ContinuousOn w {y | 0 < y.1}) :
    ∃ (U : Set (ℝ × Space n)) (L R M : ℝ) (s : Finset (Index n)),
      IsCompact U ∧ F ⊆ U ∧ U ⊆ positive E ∧ IsGreatest ((fun y => |w y|) '' U) M ∧
      0 ≤ M ∧ 0 < L ∧ L ≤ d₀ ∧ 0 < R ∧ R ≤ L ∧ R ≤ σ ∧
      R^2 / L^2 + M^(p-1) * R^2 ≤ γ ∧ M^(p-1) * R^2 ≤ 1 ∧
      (s : Set (Index n)) = selected F L R ∧
      ∀ i ∈ s, cylinder L R i ⊆ U ∧ 0 < xi E L R i ∧
        xi E L R i * R^(alpha p hp + 2) ≤ δ ∧
        ∀ y ∈ cylinder L R i, xi E L R i ≤ E y ∧ E y ≤ 2 * xi E L R i ∧ |w y| ≤ M := by
  obtain ⟨U,hu,hfu,hue,L,hL,hLd,hc⟩ := comparison_below hd₀ hF hne hpos hE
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
  refine ⟨U,L,R,M,fin.toFinset,hu,hfu,hue,hM,hm,hL,hLd,hr,hRL,hRσ,hg,small,
    fin.coe_toFinset,?_⟩
  intro i hi
  obtain ⟨sub,hξ,hAξ,hosc⟩ := hc R hr hRL i (fin.mem_toFinset.mp hi)
  exact ⟨sub,hξ,(mul_le_mul_of_nonneg_right (hA.2 hAξ) (by positivity)).trans hd,
    fun y hy => ⟨(hosc y hy).1,(hosc y hy).2,hM.2 (mem_image_of_mem _ (sub hy))⟩⟩

end Strauss.High.Grid
end
