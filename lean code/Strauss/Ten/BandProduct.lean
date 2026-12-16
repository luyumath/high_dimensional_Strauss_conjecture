module

public import Strauss.Ten.BandOverlap

/-! The Fourier support of the separated products in the L⁴ endpoint of 5.A8. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


abbrev Schwartz10 := 𝓢(Space 10, ℂ)

def schwartzProduct : Schwartz10 →ₗ[ℂ] Schwartz10 →L[ℂ] Schwartz10 :=
  SchwartzMap.pairing (ContinuousLinearMap.lsmul ℂ ℂ)

theorem schwartzProduct_apply (f g : Schwartz10) (x : Space 10) :
    schwartzProduct f g x = f x * g x := rfl

def lowerSet (s : Finset ℤ) (m : ℤ) : Finset ℤ := s.filter (· ≤ m)

def partialBand (s : Finset ℤ) (a : ℤ → Schwartz10) (m : ℤ) :=
  ∑ j ∈ lowerSet s m, a j

def ShellFamily (a : ℤ → Schwartz10) : Prop :=
  ∀ j, Function.support (⇑(𝓕 (a j) : Schwartz10)) ⊆ shell j 2

theorem qSmooth_family (f : ℤ → Schwartz10) : ShellFamily (fun j ↦ qSmooth j (f j)) :=
  fun j ↦ subset_closure.trans (qSmooth_support j (f j))

theorem low_partial_bound {a : ℤ → Schwartz10} (ha : ShellFamily a) (s : Finset ℤ)
    (j : ℤ) {η : Space 10} (hη : 𝓕 (partialBand s a (j - 6)) η ≠ 0) :
    ‖xi η‖ ≤ dyad (j - 4) := by
  rw [partialBand,fourier_sum,sum_apply] at hη
  obtain ⟨k,hk,hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hη
  have hle : k ≤ j - 6 := (Finset.mem_filter.mp hk).2
  exact (ha k hk').2.trans (dyad_mono (by omega))

theorem separated_shell {j : ℤ} {u v : Space 10} (hu : u ∈ shell j 2)
    (hv : ‖xi v‖ ≤ dyad (j-4)) : u + v ∈ shell j 3 := by
  have hsub := norm_sub_le (xi u + xi v) (xi v)
  rw [add_sub_cancel_right] at hsub
  have hadd := norm_add_le (xi u) (xi v)
  have hx : xi (u + v) = xi u + xi v := smul_add _ _ _
  rw [shell,Set.mem_ofPred_eq] at hu ⊢
  rw [hx]
  rw [dyad_sub,dyad_add] at hu ⊢
  rw [dyad_sub] at hv
  norm_num [show dyad 2 = 4 by norm_num [dyad],show dyad 3 = 8 by norm_num [dyad],
    show dyad 4 = 16 by norm_num [dyad]] at hu hv ⊢
  constructor <;> linarith [dyad_pos j]

def farBand (s : Finset ℤ) (a : ℤ → Schwartz10) (j : ℤ) :=
  schwartzProduct (a j) (partialBand s a (j-6))

theorem farBand_support {a : ℤ → Schwartz10} (ha : ShellFamily a) (s : Finset ℤ) (j : ℤ) :
    Function.support (⇑(𝓕 (farBand s a j) : Schwartz10)) ⊆ shell j 3 := by
  intro η hη
  change 𝓕 (farBand s a j) η ≠ 0 at hη
  rw [farBand,schwartzProduct,SchwartzMap.fourier_pairing,SchwartzMap.convolution_apply] at hη
  obtain ⟨u,hu,v,hv,rfl⟩ := support_convolution_subset (ContinuousLinearMap.lsmul ℂ ℂ)
    (μ := volume) (f := ⇑(𝓕 (a j) : Schwartz10)) (g := ⇑(𝓕 (partialBand s a (j-6)) : Schwartz10)) hη
  exact separated_shell (ha j hu) (low_partial_bound ha s j hv)

theorem farBand_located {a : ℤ → Schwartz10} (ha : ShellFamily a) (s : Finset ℤ) (j : ℤ) :
    Located j 3 ((farBand s a j).toLp 2) := by
  unfold Located
  rw [SchwartzMap.toLp_fourier_eq]
  filter_upwards [(𝓕 (farBand s a j) : Schwartz10).coeFn_toLp 2] with η hη
  rw [hη]
  exact fun hn ↦ farBand_support ha s j hn

end Strauss.Ten
