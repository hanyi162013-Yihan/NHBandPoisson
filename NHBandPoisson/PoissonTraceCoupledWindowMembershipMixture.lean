module

public import NHBandPoisson.PoissonTraceCoupledBandWindowCounts
public import NHBandPoisson.PlanarPoissonBorelWindowCounts
public import NHBandPoisson.PoissonTranslatedRankMembership

/-! Conditional on the limiting trace, one Poisson process supplies
the window counts for both views through their membership regions. -/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J]

def traceCoupledWindowFamily (r : ℝ) (B : I → Set ℂ) (D : J → Set ℂ) (g : ℂ) :
    I ⊕ J → Set ℂ :=
  Sum.elim B (fun j ↦ translatedWindow ((r:ℂ)*g) (D j))

def traceCoupledWindowMembershipLaw (r : ℝ) (B : I → Set ℂ) (D : J → Set ℂ) (g : ℂ) :
    Measure ((I → ℕ) × (J → ℕ)) :=
  let S := traceCoupledWindowFamily r B D g
  let C (k : PlanarPoissonSample.WindowMembershipPatterns (I ⊕ J)) :=
    PlanarPoissonSample.windowMembershipRegion S k.val
  (planarPoissonWindowCountVectorLaw C).map
    (fun x ↦ let c := PlanarPoissonSample.windowCountsOfMembershipCounts x
      (c ∘ Sum.inl,c ∘ Sum.inr))

set_option maxHeartbeats 5300000 in
theorem lintegral_poissonTraceCoupledWindowCountLaw_eq_membershipMixture
    (r : ℝ) {B : I → Set ℂ} {D : J → Set ℂ}
    (hB : ∀ i, IsCompact (B i)) (hD : ∀ j, IsCompact (D j))
    {H : ((I → ℕ) × (J → ℕ)) → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ v,H v ∂((poissonTraceCoupledLimitLaw r).map (traceCoupledWindowCountReadout B D) :
          Measure ((I → ℕ) × (J → ℕ)))) =
      ∫⁻ g,∫⁻ v,H v ∂traceCoupledWindowMembershipLaw r B D g ∂circularGaussian 1 := by
  let γ := circularGaussian 1
  let Q := (unitPlanarPoissonLaw : Measure PlanarVagueMeasure)
  let T := traceCenteredSpectrumReadout r
  let V := traceCoupledWindowCountReadout B D
  have hT : Measurable T :=
    (continuous_traceCenteredSpectrumReadout.comp (continuous_const.prodMk continuous_id)).measurable
  have hV : Measurable V := measurable_traceCoupledWindowCountReadout hB hD
  change (∫⁻ v,H v ∂((γ.prod Q).map T).map V) =
    ∫⁻ g,∫⁻ v,H v ∂traceCoupledWindowMembershipLaw r B D g ∂γ
  rw [Measure.map_map hV hT,lintegral_map hH (hV.comp hT)]
  change (∫⁻ p,(H ∘ V ∘ T) p ∂γ.prod Q) = _
  rw [lintegral_prod _ (hH.comp (hV.comp hT)).aemeasurable]
  apply lintegral_congr
  intro g
  let S := traceCoupledWindowFamily r B D g
  let R (x : (I ⊕ J) → ℕ) := (x ∘ Sum.inl,x ∘ Sum.inr)
  have hS (i : I ⊕ J) : MeasurableSet (S i) := by
    cases i with
    | inl i => exact (hB i).measurableSet
    | inr j => exact measurableSet_translatedWindow _ (hD j).measurableSet
  have hSb (i : I ⊕ J) : Bornology.IsBounded (S i) := by
    cases i with
    | inl i => exact (hB i).isBounded
    | inr j => exact ((hD j).image (continuous_id.add continuous_const)).isBounded
  have hR : Measurable R := Measurable.of_discrete
  have hRead : Measurable (fun p : PlanarVagueMeasure ↦ (H ∘ V ∘ T) (g,p)) :=
    (hH.comp (hV.comp hT)).comp (measurable_const.prodMk measurable_id)
  change (∫⁻ p,(H ∘ V ∘ T) (g,p) ∂PlanarPoissonSample.law.map PlanarPoissonSample.configuration) = _
  rw [lintegral_map hRead PlanarPoissonSample.continuous_configuration.measurable]
  have hLaw : traceCoupledWindowMembershipLaw r B D g =
      (PlanarPoissonSample.borelWindowCountVectorLaw S).map R := by
    rw [PlanarPoissonSample.borelWindowCountVectorLaw_eq_membershipProduct hS hSb,
      Measure.map_map hR Measurable.of_discrete]
    rfl
  rw [hLaw,lintegral_map hH hR]
  change _ = ∫⁻ v,(H ∘ R) v ∂PlanarPoissonSample.borelWindowCountVectorLaw S
  rw [PlanarPoissonSample.borelWindowCountVectorLaw,
    lintegral_map (hH.comp hR) (PlanarPoissonSample.measurable_borelWindowCountVector hS)]
  apply lintegral_congr
  intro x
  change H (V (T (g,PlanarPoissonSample.configuration x))) =
    H (R (fun i ↦ ⌊(PlanarPoissonSample.atoms x (S i)).toReal⌋₊))
  congr 1
  apply Prod.ext
  · rfl
  · funext j
    change ⌊(PlanarVagueMeasure.translate ((r:ℂ)*g) (PlanarPoissonSample.configuration x)).measure.real (D j)⌋₊ =
      ⌊(PlanarPoissonSample.atoms x (translatedWindow ((r:ℂ)*g) (D j))).toReal⌋₊
    rw [measureReal_def,PlanarPoissonSample.measure_translate_configuration_apply _ _ (hD j).measurableSet]

end NHBandPoisson

