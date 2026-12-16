module

public import Strauss.Ten.Bands
public import Strauss.Ten.UnitWave

/-! Homogeneous pieces in 5.A9 with frequency ξ = 2πη and j ranging over all integers. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal


namespace Strauss.Ten
open Strauss.Free



def homSymbol (j : ℤ) (η : Space 10) : ℝ :=
  scalarCut.littlewoodPaley j ‖xi η‖

theorem homSymbol_chi (j : ℤ) (η : Space 10) :
    homSymbol j η = chi ((2 : ℝ)^(-j) • xi η) - chi ((2 : ℝ)^(1-j) • xi η) := by
  rw [homSymbol,ContDiffBump.littlewoodPaley_apply,show 1-j = -(j-1) by omega,
    zpow_neg,zpow_neg,chi,chi,norm_smul,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ ((2 : ℝ)^j)⁻¹),
    Real.norm_of_nonneg (by positivity : 0 ≤ ((2 : ℝ)^(j-1))⁻¹)]
  rfl

theorem homSymbol_continuous (j : ℤ) : Continuous (homSymbol j) :=
  (scalarCut.contDiff_littlewoodPaley (n := 0) j).continuous.comp continuous_norm_xi

theorem homSymbol_abs (j : ℤ) (η : Space 10) : |homSymbol j η| ≤ 1 :=
  scalarCut.abs_littlewoodPaley_le_one j _

theorem homSymbol_shell {j : ℤ} {η : Space 10} (h : homSymbol j η ≠ 0) :
    η ∈ shell j 1 := by
  constructor
  · by_contra! hl
    apply h
    apply scalarCut.littlewoodPaley_eq_zero_of_norm_le
    simpa [scalarCut,dyad] using hl.le
  · by_contra! hu
    apply h
    apply scalarCut.littlewoodPaley_eq_zero_of_le_norm
    simpa [scalarCut,dyad,zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0)] using hu.le

theorem homSymbol_zero (j : ℤ) : homSymbol j 0 = 0 := by
  simp only [homSymbol,xi,smul_zero,norm_zero,ContDiffBump.littlewoodPaley_apply_zero]

theorem homSymbol_hasSum {η : Space 10} (h : η ≠ 0) :
    HasSum (fun j ↦ homSymbol j η) 1 := by
  apply scalarCut.hasSum_littlewoodPaley
  rw [norm_xi]
  positivity

theorem homSymbol_overlap :
    ∃ L : ℕ, ∀ (s : Finset ℤ) (η : Space 10), ∑ j ∈ s, homSymbol j η ^ 2 ≤ L := by
  obtain ⟨L,hL⟩ := scalarCut.exists_sum_sq_littlewoodPaley_le
  exact ⟨L,fun s η ↦ hL s ‖xi η‖⟩

def homPart (j : ℤ) (f : L2 10) : L2 10 :=
  𝓕⁻ (applySymbol (homSymbol j) (homSymbol_continuous j) 1 (homSymbol_abs j) (𝓕 f))

theorem homPart_fourier (j : ℤ) (f : L2 10) :
    𝓕 (homPart j f) =ᵐ[volume] fun η ↦ (homSymbol j η : ℂ) * (𝓕 f : L2 10) η := by
  rw [homPart,fourier_fourierInv_eq]
  simp_rw [← Complex.real_smul]
  exact (symbol_memLp _ (homSymbol_continuous j) _ (homSymbol_abs j) (𝓕 f)).coeFn_toLp

theorem homPart_located (j : ℤ) (f : L2 10) : Located j 1 (homPart j f) := by
  filter_upwards [homPart_fourier j f] with η he
  intro hn
  exact homSymbol_shell fun h ↦ hn (by rw [he,h,Complex.ofReal_zero,zero_mul])

theorem homPart_sq (j : ℤ) (f : L2 10) :
    ‖homPart j f‖ₑ ^ 2 = ∫⁻ η, ENNReal.ofReal (homSymbol j η ^ 2) * ‖(𝓕 f : L2 10) η‖ₑ ^ 2 := by
  simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using
    (Rd.enorm_sq_eq_lintegral_of_fourier_ae_eq (w := fun η ↦ (homSymbol j η : ℂ))
      (g := f) (h := homPart j f) (homPart_fourier j f))

end Strauss.Ten
