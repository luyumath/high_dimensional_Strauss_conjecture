module

public import Strauss.High.Boxes
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Oscillation of the residual on the enlarged cylinders, before the radius is fixed. -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace Strauss.High.Grid

variable {n : ℕ} {L R : ℝ}

variable {F : Set (ℝ × Space n)} {E : ℝ × Space n → ℝ}

/-- The enlarged closed cylinder on which the minimum is taken. -/
def cylinder (L R : ℝ) (i : Index n) : Set (ℝ × Space n) :=
  closedOuter L i.1 ×ˢ closedCube R i.2

theorem cylinder_compact (L R : ℝ) (i : Index n) : IsCompact (cylinder L R i) :=
  isCompact_Icc.prod (cube_compact _ _)

theorem hit (hL : 0 < L) {i : Index n} (hi : i ∈ selected F L R) :
    ∃ y ∈ F, y ∈ cylinder L R i :=
  let ⟨y,hy,ht,hx⟩ := hi
  ⟨y,hy,outer_closed _ _ (core_outer hL ht),hx⟩

theorem cylinder_dist (hL : 0 < L) (hR : 0 < R) (hRL : R ≤ L) {i : Index n}
    {x y : ℝ × Space n} (hx : x ∈ cylinder L R i) (hy : y ∈ cylinder L R i) :
    dist x y ≤ (3 + 2 * Real.sqrt n) * L :=
  have ht : dist x.1 y.1 ≤ 3*L :=
    (Real.dist_eq x.1 y.1).symm ▸ abs_sub_le_iff.mpr
      ⟨by linarith only [hx.1.2,hy.1.1], by linarith only [hy.1.2,hx.1.1]⟩
  have hs := (cube_dist hR.le hx.2 hy.2).trans
    (mul_le_mul_of_nonneg_left hRL (by positivity))
  by
    rw [Prod.dist_eq, add_mul]
    exact max_le (ht.trans (le_add_of_nonneg_right (by positivity)))
      (hs.trans (le_add_of_nonneg_left (by positivity)))

def positive (E : ℝ × Space n → ℝ) : Set (ℝ × Space n) :=
  {y | 0 < y.1} ∩ E ⁻¹' Ioi 0

theorem positive_open (hE : ContinuousOn E {y | 0 < y.1}) : IsOpen (positive E) :=
  hE.isOpen_inter_preimage (isOpen_lt continuous_const continuous_fst) isOpen_Ioi

def xi (E : ℝ × Space n → ℝ) (L R : ℝ) (i : Index n) : ℝ :=
  sInf (E '' cylinder L R i)

/-- The same length works for every smaller positive radius. -/
theorem comparison (hF : IsCompact F) (hne : F.Nonempty) (hpos : F ⊆ positive E)
    (hE : ContinuousOn E {y | 0 < y.1}) :
    ∃ U : Set (ℝ × Space n), IsCompact U ∧ F ⊆ U ∧ U ⊆ positive E ∧
      ∃ L : ℝ, 0 < L ∧ ∀ R : ℝ, 0 < R → R ≤ L → ∀ i ∈ selected F L R,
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
  obtain ⟨L,hL,hLc⟩ := exists_between (div_pos (lt_min hd hδ) hc)
  have hsmall : c * L < min d δ := (mul_comm _ _).trans_lt ((lt_div_iff₀ hc).mp hLc)
  refine ⟨U,hu,hfu,hdF,L,hL,?_⟩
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

end Strauss.High.Grid
end
