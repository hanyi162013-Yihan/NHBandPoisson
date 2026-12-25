module

public import NHBandPoisson.BandWindowConfiguration
public import NHBandPoisson.UniformRadialTail

/-! A Borel partition may omit a null set when testing the restriction
of a Gaussian spectrum in an observation window. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace NHBandPoisson

open FinitePlanarPoisson PlanarVagueMeasure

set_option maxHeartbeats 1650000 in
theorem abs_integral_scaledBandWindowConfiguration_sub_poisson_le_of_counts
    {W L : ℕ} (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ] (s : ℝ) (z : ℂ)
    {Q : Set ℂ} (hQ : MeasurableSet Q) (hQb : Bornology.IsBounded Q)
    {I : Type*} [Fintype I] {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i))
    (hSub : ∀ i,B i⊆Q) (hDis : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hCover : (⋃ i,B i)=ᵐ[(volume:Measure ℂ)] Q)
    (hAvoid : ∀ᵐ A ∂μ,scaledBandWindowCount s z (Q\(⋃ i,B i)) A=0)
    (a : I→ℂ) {r : ℝ} (hr : 0≤r) (hNear : ∀ i u,u∈B i → ‖u-a i‖≤r)
    {ε : ℝ} (hVar : ∀ S : Set (I→ℕ),
      |(scaledBandWindowCountVectorLaw μ s z B).real S-
        (PlanarPoissonSample.borelWindowCountVectorLaw B).real S|≤ε)
    {F : PlanarVagueMeasure→ℝ} (hF : Measurable F) (hBound : ∀ x,F x∈Icc (0:ℝ) 1)
    {K : ℝ} (hLip : LocationLipschitz.{0} F K) (hK : 0≤K) :
    |(∫ A,F (scaledBandWindowConfiguration s z Q A) ∂μ)-
      (∫ p,F p ∂windowLaw Q hQb)|≤
      ε+K*r*((∫ A,(scaledBandWindowCount s z Q A:ℝ) ∂μ)+volume.real Q) := by
  let U := ⋃ i,B i
  have hU : MeasurableSet U := MeasurableSet.iUnion hB
  have hUQ : U⊆Q := iUnion_subset hSub
  have hUb := hQb.subset hUQ
  let X (A : BandMatrix W L) := fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)
  have hX : Measurable X := measurable_unfoldedRingEigenvalues s z
  have hObs := abs_integral_finiteWindowConfiguration_sub_poisson_le_of_counts μ hX hU hUb hB
    (subset_iUnion B) hDis Subset.rfl a hNear hVar hF hBound hLip hK
  have hEq : (fun A ↦ F (scaledBandWindowConfiguration s z U A))=ᵐ[μ]
      (fun A ↦ F (scaledBandWindowConfiguration s z Q A)) :=
    hAvoid.mono fun A hA ↦ congrArg F (scaledBandWindowConfiguration_eq_of_diffCount_zero s z hU hQ hUQ A hA)
  change |(∫ A,F (scaledBandWindowConfiguration s z U A) ∂μ)-(∫ p,F p ∂windowLaw U hUb)|≤
    ε+K*r*((∫ A,(scaledBandWindowCount s z U A:ℝ) ∂μ)+volume.real U) at hObs
  rw [integral_congr_ae hEq,windowLaw_eq_of_ae_eq hUb hQb hCover,
    show volume.real U=volume.real Q from congrArg ENNReal.toReal (measure_congr hCover)] at hObs
  refine hObs.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK hr)) _)
  apply add_le_add_left
  apply integral_mono (integrable_scaledBandWindowCount_real μ s z hU)
    (integrable_scaledBandWindowCount_real μ s z hQ)
  intro A
  change (scaledBandWindowCount s z U A:ℝ)≤(scaledBandWindowCount s z Q A:ℝ)
  exact_mod_cast scaledBandWindowCount_mono s z A hUQ

end NHBandPoisson
