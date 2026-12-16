module

public import Strauss.Ten.WaveDecay
public import Strauss.Ten.Vendor.TauCompat.Wave436.Analysis.PDE.Wave.HalfWave
public import Strauss.Ten.Vendor.TauCompat.Wave436.Analysis.Fourier.WaveMultiplier
public import Strauss.Ten.Vendor.TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-! The unit frequency symbol in Mathlib coordinates, including smoothness at zero. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set TauCeti Filter Topology

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {χ : Space 10 → ℝ}

theorem IsWaveCut.square (hc : IsWaveCut χ) : IsWaveCut (fun ξ ↦ χ ξ ^ 2) where
  smooth := hc.smooth.pow 2
  radial := (Function.isRadial_def _).mpr fun {_ _} h ↦
    congrArg (fun a : ℝ ↦ a ^ 2) ((Function.isRadial_def _).mp hc.radial h)
  supp := by
    rw [show (fun ξ ↦ χ ξ ^ 2) = χ * χ from funext (fun ξ ↦ sq (χ ξ))]
    exact tsupport_mul_subset_left.trans hc.supp

theorem IsWaveCut.xi_support (hc : IsWaveCut χ) :
    tsupport (fun η ↦ χ (xi η)) ⊆ ({0}ᶜ : Set (Space 10)) := by
  apply subset_compl_singleton_iff.mpr
  have h : xi (0:Space 10) ∉ tsupport χ := by
    intro h
    have hi := (hc.supp h).1
    norm_num [xi] at hi
  have he : Continuous (xi (n := 10)) := by unfold xi; fun_prop
  exact notMem_tsupport_iff_eventuallyEq.mpr
    ((notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto (he.tendsto 0))

theorem IsWaveCut.symbol_smooth (hc : IsWaveCut χ) (t : ℝ) :
    ContDiff ℝ ∞ (fun η : Space 10 ↦ χ (xi η) • phaseSymbol sqrtNegLaplacianSymbol t η) := by
  have hh : ContDiff ℝ ∞ (xi (n := 10)) := by unfold xi; fun_prop
  exact (contDiffOn_phaseSymbol_sqrtNegLaplacianSymbol t).contDiff_smul_of_tsupport_subset
    isOpen_compl_singleton (hc.smooth.comp hh).contDiffOn hc.xi_support

def IsWaveCut.symbol (hc : IsWaveCut χ) (t : ℝ) : 𝓢(Space 10, ℂ) :=
  ((hc.compact.comp_smul (by positivity : 2 * Real.pi ≠ 0)).smul_right
    (f' := phaseSymbol sqrtNegLaplacianSymbol t)).toSchwartzMap (hc.symbol_smooth t)

theorem IsWaveCut.symbol_apply (hc : IsWaveCut χ) (t : ℝ) (η : Space 10) :
    hc.symbol t η = phaseSymbol sqrtNegLaplacianSymbol t η * (χ (xi η) : ℂ) := by
  change χ (xi η) • phaseSymbol sqrtNegLaplacianSymbol t η = _
  rw [Complex.real_smul,mul_comm]

theorem IsWaveCut.symbol_oscillation (hc : IsWaveCut χ) (t : ℝ) (η : Space 10) :
    hc.symbol t η = oscillation t ‖xi η‖ * (χ (xi η) : ℂ) := by
  rw [hc.symbol_apply,phaseSymbol_apply,sqrtNegLaplacianSymbol_apply,oscillation,norm_xi]

theorem IsWaveCut.symbol_norm (hc : IsWaveCut χ) (t : ℝ) (η : Space 10) :
    ‖hc.symbol t η‖ = |χ (xi η)| := by
  rw [hc.symbol_apply,norm_mul,norm_phaseSymbol,one_mul,Complex.norm_real,Real.norm_eq_abs]

theorem IsWaveCut.symbol_star (hc : IsWaveCut χ) (t : ℝ) (η : Space 10) :
    star (hc.symbol t η) = hc.symbol (-t) η := by
  rw [hc.symbol_apply,star_mul,star_phaseSymbol,hc.symbol_apply,Complex.star_def,
    Complex.conj_ofReal,mul_comm]

theorem IsWaveCut.symbol_product (hc : IsWaveCut χ) (t τ : ℝ) (η : Space 10) :
    hc.symbol t η * hc.symbol τ η = hc.square.symbol (t + τ) η := by
  rw [hc.symbol_apply,hc.symbol_apply,hc.square.symbol_apply,phaseSymbol_add,Complex.ofReal_pow]
  ring

end Strauss.Ten
