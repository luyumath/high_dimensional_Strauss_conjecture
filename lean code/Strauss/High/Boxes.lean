module

public import Strauss.High.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Closed spatial boxes, their faces and the diameter in Section 3.4. -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace Strauss.High.Grid

variable {n : ℕ} {L R : ℝ}

theorem cube_subset (R : ℝ) (z : Fin n → ℤ) : cube R z ⊆ closedCube R z :=
  fun _ hx j => (hx j).le

theorem cube_open (R : ℝ) (z : Fin n → ℤ) : IsOpen (cube R z) :=
  have h : cube R z = ⋂ j, {x : Space n | |x j - 2 * R * (z j : ℝ)| < R} :=
    by ext x; simp only [cube, mem_ofPred_eq, mem_iInter]
  h.symm ▸ isOpen_iInter_of_finite (fun j =>
    isOpen_lt (((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).sub continuous_const).abs)
      continuous_const)

theorem cube_compact (R : ℝ) (z : Fin n → ℤ) : IsCompact (closedCube R z) :=
  let a (j : Fin n) := 2 * R * (z j : ℝ)
  let I (j : Fin n) := Icc (a j - R) (a j + R)
  have hi (x : Space n) : x ∈ closedCube R z ↔ x.ofLp ∈ univ.pi I :=
    ⟨fun hx j _ => ⟨by linarith only [(abs_le.mp (hx j)).1],
                    by linarith only [(abs_le.mp (hx j)).2]⟩,
     fun hx j => abs_le.mpr ⟨by linarith only [(hx j (mem_univ j)).1],
                             by linarith only [(hx j (mem_univ j)).2]⟩⟩
  have h : closedCube R z = WithLp.toLp 2 '' (univ.pi I) :=
    Set.ext fun x => ⟨fun hx => ⟨x.ofLp,(hi x).mp hx, WithLp.toLp_ofLp _ _⟩,
      fun ⟨y,hy,e⟩ => e ▸ (hi (WithLp.toLp 2 y)).mpr hy⟩
  h.symm ▸ (isCompact_univ_pi (s := I) (fun _ => isCompact_Icc)).image
      (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ))

/-- Only spatial faces are discarded. There is no exceptional time set. -/
theorem cube_ae (R : ℝ) (z : Fin n → ℤ) :
    cube R z =ᵐ[volume] closedCube R z :=
  let a (j : Fin n) := 2 * R * (z j : ℝ)
  let I (j : Fin n) := Ioo (a j - R) (a j + R)
  let J (j : Fin n) := Icc (a j - R) (a j + R)
  have h : (univ.pi I) =ᵐ[(volume : Measure (Fin n → ℝ))] (univ.pi J) :=
    Measure.pi_Ioo_ae_eq_pi_Icc (μ := fun _ : Fin n => (volume : Measure ℝ))
  have h₁ : cube R z = (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' (univ.pi I) :=
    Set.ext fun x => ⟨fun hx j _ => ⟨by linarith only [(abs_lt.mp (hx j)).1],
        by linarith only [(abs_lt.mp (hx j)).2]⟩,
      fun hx j => abs_lt.mpr ⟨by linarith only [(hx j (mem_univ j)).1],
        by linarith only [(hx j (mem_univ j)).2]⟩⟩
  have h₂ : closedCube R z = (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' (univ.pi J) :=
    Set.ext fun x => ⟨fun hx j _ => ⟨by linarith only [(abs_le.mp (hx j)).1],
        by linarith only [(abs_le.mp (hx j)).2]⟩,
      fun hx j => abs_le.mpr ⟨by linarith only [(hx j (mem_univ j)).1],
        by linarith only [(hx j (mem_univ j)).2]⟩⟩
  by
    rw [h₁,h₂]
    exact (PiLp.volume_preserving_ofLp (Fin n)).quasiMeasurePreserving.preimage_ae_eq h

theorem cube_dist (hR : 0 ≤ R) {z : Fin n → ℤ} {x y : Space n}
    (hx : x ∈ closedCube R z) (hy : y ∈ closedCube R z) :
    dist x y ≤ 2 * Real.sqrt n * R :=
  have h (j : Fin n) : dist (x j) (y j) ≤ 2*R :=
    calc
      _ = |x j - y j| := Real.dist_eq _ _
      _ ≤ |x j - 2 * R * (z j : ℝ)| + |y j - 2 * R * (z j : ℝ)| :=
        abs_sub_le _ _ _ |>.trans_eq (by rw [abs_sub_comm (2 * R * (z j : ℝ))])
      _ ≤ 2 * R := by linarith only [hx j,hy j]
  calc
    dist x y = Real.sqrt (∑ j, dist (x j) (y j) ^ 2) := EuclideanSpace.dist_eq _ _
    _ ≤ Real.sqrt (∑ _ : Fin n, (2*R)^2) := Real.sqrt_le_sqrt
      (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ dist_nonneg (h j) _)
    _ = Real.sqrt ((n : ℝ) * (2*R)^2) := by simp
    _ = 2 * Real.sqrt n * R := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      ring

theorem core_outer (hL : 0 < L) {k : ℤ} : core L k ⊆ outer L k :=
  fun _ ht => ⟨by linarith only [hL,ht.1], by linarith only [hL,ht.2]⟩

theorem outer_closed (L : ℝ) (k : ℤ) : outer L k ⊆ closedOuter L k :=
  Ioo_subset_Icc_self

end Strauss.High.Grid
end
