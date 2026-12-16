module

public import Strauss.Ten.TenForward

/-! The reversed velocity leaves both the contraction radius and the data threshold unchanged. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set Metric
open scoped ContDiff

namespace Strauss.Ten
open Strauss.Free

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)
variable {f g : Space 10 → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
  (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) {ε : ℝ}

theorem smoothInitial_neg :
    smoothInitial hg.neg hgc.neg = -smoothInitial hg hgc := by
  apply Lp.ext
  filter_upwards [smoothInitial_ae hg.neg hgc.neg,Lp.coeFn_neg (smoothInitial hg hgc),
    smoothInitial_ae hg hgc] with x hx hy hz
  rw [hx,hy,Pi.neg_apply,hz,Complex.ofReal_neg]

theorem hsNorm_neg (σ : ℝ) (w : L2 10) : hsNorm σ (-w) = hsNorm σ w := by
  have he := eHsSq_real_smul σ (-1) w
  norm_num at he
  rw [hsNorm,he,hsNorm]

theorem reverse_size (σ : ℝ) :
    dataSize σ (smoothInitial hf hfc) (smoothInitial hg.neg hgc.neg) =
    dataSize σ (smoothInitial hf hfc) (smoothInitial hg hgc) := by
  rw [smoothInitial_neg,dataSize,hsNorm_neg,dataSize]

theorem reverse_radius (ε : ℝ) :
    tenRadius p h₂ h₃ ε (smoothInitial hf hfc) (smoothInitial hg.neg hgc.neg) =
    tenRadius p h₂ h₃ ε (smoothInitial hf hfc) (smoothInitial hg hgc) := by
  unfold tenRadius
  rw [reverse_size]

theorem reverse_threshold :
    tenEpsilon p h₂ h₃ (smoothInitial hf hfc) (smoothInitial hg.neg hgc.neg) =
    tenEpsilon p h₂ h₃ (smoothInitial hf hfc) (smoothInitial hg hgc) := by
  unfold tenEpsilon
  rw [reverse_size]

theorem tenReverse (he : 0 < ε)
    (he' : ε < tenEpsilon p h₂ h₃ (smoothInitial hf hfc) (smoothInitial hg hgc)) :
    ∃ u U V, ForwardSolution p h₂ h₃ (tenCp p h₂ h₃) ε hf hfc hg.neg hgc.neg u U V := by
  apply tenForward p h₂ h₃ hf hfc hg.neg hgc.neg he
  rwa [reverse_threshold]

end Strauss.Ten
