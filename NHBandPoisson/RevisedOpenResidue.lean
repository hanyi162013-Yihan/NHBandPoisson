module

public import NHBandPoisson.RevisedOpenRegression
public import NHBandPoisson.ColumnPathDisk

/-! Open-path Kac–Rice with a continuous cofactor numerator. Cancellation
uses the scalar Jacobian on the pinned chart, including the case when
the cofactor of the marked row itself vanishes. -/

@[expose] public noncomputable section

open MeasureTheory Metric
open scoped ENNReal Matrix

namespace NHBandPoisson.RevisedOpen

variable {W ℓ : ℕ}

def residueWeight (N : BandMatrix W ℓ → ℝ) (p : ℂ × BandMatrix W ℓ) : ℝ≥0∞ :=
  let S := p.2-p.1 • 1
  ENNReal.ofReal (N S / ‖S.charpoly.coeff 1‖^2)

theorem measurable_residueWeight {N : BandMatrix W ℓ → ℝ} (hN : Continuous N) :
    Measurable (residueWeight N) := by
  let S (p : ℂ × BandMatrix W ℓ) := p.2-p.1 • 1
  have hS : Continuous S := continuous_snd.sub (continuous_fst.smul continuous_const)
  exact ENNReal.measurable_ofReal.comp ((hN.comp hS).measurable.div
    (((continuous_charpoly_coeff 1).comp hS).norm.pow 2).measurable)

theorem cancel_residueWeight (N : BandMatrix W ℓ → ℝ) (i : Site W ℓ)
    (A : BandMatrix W ℓ) (x : BandVector W ℓ)
    (hE : A *ᵥ pinnedVector i x=x i • pinnedVector i x)
    (hJ : (pinnedResidualJacobianMatrix A i x).det≠0) :
    ENNReal.ofReal (‖(pinnedResidualJacobianMatrix A i x).det‖^2)*residueWeight N (x i,A)=
      ENNReal.ofReal (N (A-x i • 1)) := by
  simp only [residueWeight,← norm_det_pinnedResidualJacobian_eq_charpoly_coeff _ _ _ hE]
  rw [← ENNReal.ofReal_mul (sq_nonneg _),mul_div_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hJ))]

def conditionedValue (N : BandMatrix W ℓ → ℝ) (v : BandVector W ℓ) (w : ℂ) :=
  ∫⁻ y, ENNReal.ofReal (N (openProjectiveConditionedMatrix v w y-w • 1)) ∂openKernelRowsLaw W ℓ

def chartReadout (i : Site W ℓ) (p : OpenSpectralSample W ℓ) :=
  pinnedCoordinates i (indexedRightEigenpair p.2 p.1)

theorem measurable_chartReadout (i : Site W ℓ) : Measurable (chartReadout i) :=
  measurable_from_prod_countable_left fun j ↦
    (measurable_pinnedCoordinates i).comp (measurable_indexedRightEigenpair j)

theorem lintegral_disk_cofactor
    (hW : 0<W) (hℓ : 0<ℓ) (z : ℂ) (r : ℝ)
    {N : BandMatrix W ℓ → ℝ} (hN : Continuous N)
    {U : OpenSpectralSample W ℓ → ℝ≥0∞}
    (hres : ∀ᵐ p ∂openSpectralCountingLaw W ℓ, U p=residueWeight N (orderedEigenvalues p.1 p.2,p.1))
    {F : BandVector W ℓ → ℝ≥0∞} (hF : Measurable F) :
    let i := firstBandSite hW hℓ
    (∫⁻ p in openSpectralDiskEvent z r,U p*F (chartReadout i p) ∂openSpectralCountingLaw W ℓ)=
      ∫⁻ x in pinnedDomain i, openProjectiveActionWeight (pinnedVector i x) (x i)*
        conditionedValue N (pinnedVector i x) (x i)*
        (ball z r).indicator (fun _ ↦ F x) (x i) ∂volume := by
  intro i
  let f (x : BandVector W ℓ) := (ball z r).indicator (fun _ ↦ F x) (x i)
  have hf : Measurable f := by
    have hb : MeasurableSet {x : BandVector W ℓ | x i∈ball z r} :=
      (measurable_pi_apply i) measurableSet_ball
    exact hF.indicator hb
  have hmeas := measurable_residueWeight hN
  have hz : Measurable (fun p : OpenSpectralSample W ℓ ↦ orderedEigenvalues p.1 p.2) :=
    measurable_from_prod_countable_left fun j ↦ measurable_orderedEigenvalues.eval (a:=j)
  have hV : Measurable (fun p : OpenSpectralSample W ℓ ↦
      residueWeight N (orderedEigenvalues p.1 p.2,p.1)*F (chartReadout i p)) :=
    (hmeas.comp (hz.prodMk measurable_fst)).mul (hF.comp (measurable_chartReadout i))
  have hEq := lintegral_regression hW hℓ hmeas (fun w A ↦ N (A-w • 1))
    (fun w ↦ hN.comp (continuous_id.sub continuous_const)) (cancel_residueWeight N i) hf
  refine Eq.trans ?_ hEq
  rw [lintegral_congr_ae (ae_restrict_of_ae (hres.mono (fun p hp ↦
    congrArg (fun u ↦ u*F (chartReadout i p)) hp))),lintegral_poissonSampleDisk z r hV]
  apply lintegral_congr
  intro A
  apply Finset.sum_congr rfl
  intro j _
  classical
  simp only [f,i,chartReadout,pinnedCoordinates_at_pin,indexedRightEigenpair,Set.indicator_apply,
    openSpectralDiskEvent,Set.mem_ofPred_eq,mul_ite,mul_zero]

end NHBandPoisson.RevisedOpen
