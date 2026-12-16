module

public import Strauss.Space
public import Mathlib.Data.Pi.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The finite mesh of Section 3.4, retaining the end times of every core interval. -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace Strauss.High.Grid

variable {n : ℕ} {L R : ℝ}

abbrev Index (n : ℕ) := ℤ × (Fin n → ℤ)

def core (L : ℝ) (k : ℤ) : Set ℝ :=
  Icc (k * L) (((k : ℝ) + 1) * L)

def outer (L : ℝ) (k : ℤ) : Set ℝ :=
  Ioo (((k : ℝ) - 1) * L) (((k : ℝ) + 2) * L)

def closedOuter (L : ℝ) (k : ℤ) : Set ℝ :=
  Icc (((k : ℝ) - 1) * L) (((k : ℝ) + 2) * L)

def cube (R : ℝ) (z : Fin n → ℤ) : Set (Space n) :=
  {x | ∀ j, |x j - 2 * R * (z j : ℝ)| < R}

def closedCube (R : ℝ) (z : Fin n → ℤ) : Set (Space n) :=
  {x | ∀ j, |x j - 2 * R * (z j : ℝ)| ≤ R}

def selected (F : Set (ℝ × Space n)) (L R : ℝ) : Set (Index n) :=
  {i | ∃ y ∈ F, y.1 ∈ core L i.1 ∧ y.2 ∈ closedCube R i.2}

theorem core_index_bounds (hL : 0 < L) {t H : ℝ} {k : ℤ}
    (ht : 0 ≤ t) (htH : t ≤ H) (hk : t ∈ core L k) :
    k ∈ Icc (-1) ⌊H / L⌋ :=
  have h : (0 : ℝ) ≤ k + 1 :=
    nonneg_of_mul_nonneg_left (ht.trans hk.2) hL
  have h' : ((-1 : ℤ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith only [h]
  ⟨Int.cast_le.mp h', Int.le_floor.mpr ((le_div_iff₀ hL).mpr (hk.1.trans htH))⟩

theorem cube_index_bounds (hR : 0 < R) {x H : ℝ} {k : ℤ}
    (hx : |x| ≤ H) (hk : |x - 2 * R * (k : ℝ)| ≤ R) :
    k ∈ Icc ⌈(-(H+R)) / (2*R)⌉ ⌊(H+R) / (2*R)⌋ :=
  have hr : 0 < 2 * R := by positivity
  ⟨Int.ceil_le.mpr ((div_le_iff₀ hr).mpr
    (by linarith only [(abs_le.mp hx).1, (abs_le.mp hk).2])),
   Int.le_floor.mpr ((le_div_iff₀ hr).mpr
    (by linarith only [(abs_le.mp hx).2, (abs_le.mp hk).1]))⟩

theorem finite_selected {F : Set (ℝ × Space n)} (hF : IsCompact F)
    (ht : ∀ y ∈ F, 0 ≤ y.1) (hL : 0 < L) (hR : 0 < R) :
    (selected F L R).Finite :=
  let ⟨H,hH⟩ := hF.exists_bound_of_continuousOn (continuous_id.continuousOn)
  let a : Fin n → ℤ := fun _ => ⌈(-(H+R)) / (2*R)⌉
  let b : Fin n → ℤ := fun _ => ⌊(H+R) / (2*R)⌋
  ((finite_Icc (-1) ⌊H / L⌋).prod (finite_Icc a b)).subset fun i hi =>
    let ⟨y,hy,hk,hz⟩ := hi
    have hb : max ‖y.1‖ ‖y.2‖ ≤ H := by simpa only [id_eq, Prod.norm_def] using hH y hy
    have hy₁ : y.1 ≤ H := (le_abs_self y.1).trans ((le_max_left _ _).trans hb)
    have hy₂ (j : Fin n) : |y.2 j| ≤ H :=
      (PiLp.norm_apply_le y.2 j).trans ((le_max_right _ _).trans hb)
    have hz' (j : Fin n) := cube_index_bounds hR (hy₂ j) (hz j)
    ⟨core_index_bounds hL (ht y hy) hy₁ hk, fun j => (hz' j).1, fun j => (hz' j).2⟩

/-- The floor convention chooses one of the closed boxes on a shared face. -/
def cell (L R : ℝ) (t : ℝ) (x : Space n) : Index n :=
  (⌊t / L⌋, fun j => ⌊x j / (2 * R) + 1/2⌋)

theorem covers {F : Set (ℝ × Space n)} {t : ℝ} {x : Space n}
    (hL : 0 < L) (hR : 0 < R) (hy : (t,x) ∈ F) :
    ∃ i ∈ selected F L R, t ∈ core L i.1 ∧ x ∈ closedCube R i.2 :=
  have ht : t ∈ core L (cell L R t x).1 :=
    ⟨(le_div_iff₀ hL).mp (Int.floor_le _),
      ((div_lt_iff₀ hL).mp (Int.lt_floor_add_one _)).le⟩
  have hx : x ∈ closedCube R (cell L R t x).2 := fun j =>
    have h : 0 < 2 * R := by positivity
    let a : ℝ := ((cell L R t x).2 j : ℝ)
    have ha : a ≤ x j / (2*R) + 1/2 := Int.floor_le _
    have hb : x j / (2*R) + 1/2 < a + 1 := Int.lt_floor_add_one _
    have ha' := (le_div_iff₀ h).mp (show a - 1/2 ≤ x j / (2*R) by linarith only [ha])
    have hb' := (div_lt_iff₀ h).mp (show x j / (2*R) < a + 1/2 by linarith only [hb])
    show |x j - 2 * R * a| ≤ R from
      abs_le.mpr ⟨by linarith only [ha'], by linarith only [hb']⟩
  ⟨cell L R t x, ⟨(t,x), hy, ht, hx⟩, ht, hx⟩

theorem unique_cube (hR : 0 < R) {x : Space n} {z : Fin n → ℤ}
    (hx : x ∈ cube R z) : z = fun j => ⌊x j / (2 * R) + 1/2⌋ :=
  funext fun j =>
    have h : 0 < 2 * R := by positivity
    have a := (le_div_iff₀ h).mpr
      (show ((z j : ℝ) - 1/2) * (2*R) ≤ x j by linarith only [(abs_lt.mp (hx j)).1])
    have b := (div_lt_iff₀ h).mpr
      (show x j < ((z j : ℝ) + 1/2) * (2*R) by linarith only [(abs_lt.mp (hx j)).2])
    (Int.floor_eq_iff.mpr ⟨by linarith only [a], by linarith only [b]⟩).symm

theorem three_intervals (hL : 0 < L) {t : ℝ} {k : ℤ} (hk : t ∈ outer L k) :
    k = ⌊t / L⌋ - 1 ∨ k = ⌊t / L⌋ ∨ k = ⌊t / L⌋ + 1 :=
  have a : k - 1 ≤ ⌊t / L⌋ :=
    Int.le_floor.mpr (by push_cast; exact ((lt_div_iff₀ hL).mpr hk.1).le)
  have b : ⌊t / L⌋ < k + 2 :=
    Int.floor_lt.mpr (by push_cast; exact (div_lt_iff₀ hL).mpr hk.2)
  by omega

open scoped Classical in
theorem overlap (hL : 0 < L) (hR : 0 < R) (s : Finset (Index n)) (t : ℝ) (x : Space n) :
    (s.filter fun i => t ∈ outer L i.1 ∧ x ∈ cube R i.2).card ≤ 3 :=
  let k := ⌊t / L⌋
  let z : Fin n → ℤ := fun j => ⌊x j / (2 * R) + 1/2⌋
  have sub : (s.filter fun i => t ∈ outer L i.1 ∧ x ∈ cube R i.2) ⊆
      ({(k - 1,z),(k,z),(k + 1,z)} : Finset (Index n)) := fun i hi =>
    have h := (Finset.mem_filter.mp hi).2
    have hz : i.2 = z := unique_cube hR h.2
    Finset.mem_insert.mpr ((three_intervals hL h.1).imp (fun he => Prod.ext he hz)
      fun h' => Finset.mem_insert.mpr (h'.imp (fun he => Prod.ext he hz)
        fun he => Finset.mem_singleton.mpr (Prod.ext he hz)))
  (Finset.card_le_card sub).trans
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp))))

end Strauss.High.Grid
end
