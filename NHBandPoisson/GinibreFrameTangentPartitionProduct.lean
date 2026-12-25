module

public import NHBandPoisson.GinibreFrameTangentFreeDensity
public import NHBandPoisson.DependentDensityProduct

/-! The tangent partition factors over the real Frobenius coordinates,
with the exact Lebesgue normalization of the Hermitian chart. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace NHBandPoisson

def ginibreScalarTangentPartition (n : ℕ) (q W : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, quadraticRingIncrementWeight q W x ∂pinnedIncrementMeasure n

theorem ginibreFrameTangentFreePartition_mul_coordinateFactor (k n : ℕ) (q W : ℝ) :
    (ginibreFrobeniusCoordinateVolumeFactor k)^n*ginibreFrameTangentFreePartition k n q W =
      (ginibreScalarTangentPartition n q W)^(Fintype.card (GinibreHermitianComponent k)) := by
  let X := Fin n → HermitianMatrixCoordinates k
  let K := GinibreHermitianComponent k
  let μ := Measure.pi (fun _ : K ↦ pinnedIncrementMeasure n)
  let F := ginibreFrameTangentFreeCoordinates (k:=k) (n:=n)
  let c := (ginibreFrobeniusCoordinateVolumeFactor k)^n
  let g := ginibreFrameTangentFreeWeight (k:=k) (n:=n) q W
  let f := quadraticRingIncrementWeight (ℓ:=n+1) q W
  have hF : MeasurePreserving F μ (c • (volume : Measure X)) :=
    ⟨measurable_ginibreFrameTangentFreeCoordinates,map_ginibreFrameTangentFreeCoordinates_pinned⟩
  have hg : Measurable g := measurable_ginibreFrameTangentFreeWeight q W
  have hf : Measurable f := measurable_quadraticRingIncrementWeight q W (n+1)
  have he (x : K → RingIncrements (n+1)) : g (F x)=∏ p : K, f (x p) := by
    unfold g F ginibreFrameTangentFreeWeight
    rw [ginibreFrameAdditiveCloseCoordinates_tangent,ginibrePositiveFrameQuadratic_eq_scalar]
    simp_rw [ginibreHermitianTangentComponent_tangentField]
    rw [Finset.mul_sum,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun p _ ↦ Real.exp_nonneg _)]
    rfl
  change c*(∫⁻ x, g x)=(∫⁻ x, f x ∂pinnedIncrementMeasure n)^(Fintype.card K)
  rw [← smul_eq_mul,← lintegral_smul_measure,← hF.lintegral_comp hg]
  simp_rw [he]
  change (∫⁻ x, ∏ p : K, f (x p) ∂μ) = _
  have hProd := @lintegral_dependent_pi_prod K _ (fun _ ↦ RingIncrements (n+1))
    (fun _ ↦ ⟨pinnedIncrementMeasure n⟩)
    (fun _ ↦ inferInstanceAs (SigmaFinite (pinnedIncrementMeasure n)))
    (fun _ ↦ f) (fun _ ↦ hf)
  change (∫⁻ x, ∏ p : K, f (x p) ∂μ)=∏ _ : K, ∫⁻ x, f x ∂pinnedIncrementMeasure n at hProd
  simpa only [Finset.prod_const,Finset.card_univ] using hProd

end NHBandPoisson
