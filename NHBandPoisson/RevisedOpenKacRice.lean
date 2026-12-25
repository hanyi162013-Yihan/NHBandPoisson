module

public import NHBandPoisson.RevisedOpenResidue

/-! Spectral and row insertions on the open path. The same conditioned
Gaussian kernel computes the two exact, untruncated disk integrals. -/

@[expose] public noncomputable section

open MeasureTheory Metric
open scoped ENNReal Matrix

namespace NHBandPoisson.RevisedOpen

variable {W ℓ : ℕ}

def traceNumerator (I : Finset (Fin ℓ)) (S : BandMatrix W ℓ) : ℝ :=
  ‖∑ b ∈ I, ∑ j : Fin W, S.adjugate (b,j) (b,j)‖^2

theorem continuous_traceNumerator (I : Finset (Fin ℓ)) :
    Continuous (traceNumerator (W:=W) I) := by
  unfold traceNumerator
  apply Continuous.pow
  apply Continuous.norm
  exact continuous_finsetSum _ fun b _ ↦ continuous_finsetSum _ fun j _ ↦
    continuous_adjugate_apply (b,j) (b,j)

theorem trace_residue (I : Finset (Fin ℓ)) (p : OpenSpectralSample W ℓ) :
    ENNReal.ofReal (‖pathColumnTrace I p‖^2)=
      residueWeight (traceNumerator I) (orderedEigenvalues p.1 p.2,p.1) := by
  let w := orderedEigenvalues p.1 p.2
  let A := p.1
  let S := A-w • 1
  have he : w • (1 : BandMatrix W ℓ)-A=(-1:ℂ) • S := by
    rw [neg_one_smul,neg_sub]
  have h : ‖pathColumnTrace I p‖ =
      ‖∑ b ∈ I, ∑ j : Fin W, S.adjugate (b,j) (b,j)‖ / ‖S.charpoly.coeff 1‖ := by
    change ‖∑ b ∈ I, ∑ j : Fin W, spectralResidueProjector A w (b,j) (b,j)‖=_
    simp only [spectralResidueProjector,he,Matrix.adjugate_smul,Matrix.smul_apply,
      smul_eq_mul,← Finset.mul_sum,norm_mul,norm_inv,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    unfold S
    rw [charpoly_coeff_one_shift,div_eq_inv_mul]
  rw [h,div_pow]
  rfl

theorem mark_residue (hW : 0<W) (a : Site W ℓ) :
    ∀ᵐ p ∂openSpectralCountingLaw W ℓ, ENNReal.ofReal (poissonSampleMark p a)=
      residueWeight (fun S ↦ rowMarkedJacobianNumerator OpenAdjacent S a)
        (orderedEigenvalues p.1 p.2,p.1) := by
  filter_upwards [ae_pathColumn_regular (n:=ℓ) hW] with p hp
  rw [poissonSampleMark_ofReal,gaussianRowSpectralMark_eq_columnProjectorMass OpenAdjacent hW _ _
    _ (orderedEigenvalues_isRoot _ _) (hp.2 a)]
  simp only [residueWeight,rowMarkedJacobianNumerator,
    norm_spectralResidueProjector_eq_shiftedAdjugate,div_pow,← Finset.sum_div]
  congr 1
  rw [div_right_comm]

def cofactorDisk (hW : 0<W) (hℓ : 0<ℓ) (z : ℂ) (r : ℝ) (N : BandMatrix W ℓ → ℝ) :=
  let i := firstBandSite hW hℓ
  ∫⁻ x in pinnedDomain i,openProjectiveActionWeight (pinnedVector i x) (x i)*
    conditionedValue N (pinnedVector i x) (x i)*
    (ball z r).indicator (fun _ ↦ (1:ℝ≥0∞)) (x i) ∂volume

theorem pathColumnDisk_kacRice (hW : 0<W) (hℓ : 0<ℓ) (I : Finset (Fin ℓ)) (z : ℂ) (r : ℝ) :
    pathColumnDisk W I z r=cofactorDisk hW hℓ z r (traceNumerator I) := by
  simpa only [pathColumnDisk,cofactorDisk,mul_one] using lintegral_disk_cofactor hW hℓ z r (continuous_traceNumerator I)
    (Filter.Eventually.of_forall (trace_residue I)) (measurable_const (a:=(1:ℝ≥0∞)))

theorem rowDisk_kacRice (hW : 0<W) (hℓ : 0<ℓ) (a : Site W ℓ) (z : ℂ) (r : ℝ) :
    (∫⁻ p in openSpectralDiskEvent z r, ENNReal.ofReal (poissonSampleMark p a)
      ∂openSpectralCountingLaw W ℓ)=
    cofactorDisk hW hℓ z r (fun S ↦ rowMarkedJacobianNumerator OpenAdjacent S a) := by
  simpa only [pathColumnDisk,cofactorDisk,mul_one] using lintegral_disk_cofactor hW hℓ z r
    (continuous_rowMarkedJacobianNumerator OpenAdjacent a)
    (mark_residue hW a) (measurable_const (a:=(1:ℝ≥0∞)))

theorem rowDisk_cap (hW : 0<W) (hℓ : 0<ℓ) (a : Site W ℓ) (z : ℂ) (r : ℝ) :
    cofactorDisk hW hℓ z r (fun S ↦ rowMarkedJacobianNumerator OpenAdjacent S a) ≤
      ENNReal.ofReal (1/Real.pi)*volume (ball z r) := by
  rw [← rowDisk_kacRice]
  exact lintegral_poissonSampleMark_le hW a z r

end NHBandPoisson.RevisedOpen
