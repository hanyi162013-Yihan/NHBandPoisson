module

public import NHBandPoisson.ProportionalPartitionBorelWindowCoupling
public import NHBandPoisson.WindowImagePointProcessLimit

/-! Restricting the proportional Poisson processes to a bounded Borel
window gives finite Poisson processes with the corresponding restricted
area intensities, independently across the subpaths. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

open PlanarVagueMeasure

theorem map_proportionalPlanarPoissonLaw_restrict_eq_finite
    (p : Ioi (0:ℝ)) {U : Set ℂ} (hU : MeasurableSet U) (hUb : Bornology.IsBounded U) :
    let : IsFiniteMeasure ((volume : Measure ℂ).restrict U) :=
      isFiniteMeasure_restrict.mpr (FinitePlanarPoisson.boundedWindow_volume_lt_top hUb).ne
    (proportionalPlanarPoissonLaw p).map (fun q ↦ q.restrict U)=
      FinitePlanarPoisson.law ((p:ℝ).toNNReal • (volume : Measure ℂ).restrict U) := by
  intro _
  let r := inverseSqrtScale p
  let F (w : ℂ) := (r:ℝ) • w
  let S := F ⁻¹' U
  let B (_ : Fin 1) := S
  let T (_ : Fin 1) := F
  have hF : Measurable F := measurable_const_smul _
  have hB (i : Fin 1) : MeasurableSet (B i) := hF hU
  have hBb (i : Fin 1) : Bornology.IsBounded (B i) := isBounded_smul_preimage_of_pos r.property hUb
  have hT (i : Fin 1) : Measurable (T i) := hF
  have hDis : Pairwise fun i j : Fin 1 ↦ Disjoint (B i) (B j) :=
    fun _ _ h ↦ (h (Subsingleton.elim _ _)).elim
  let R (q : PlanarVagueMeasure) := q.restrict U
  have hR : Measurable R := PlanarVagueMeasure.measurable_restrict hU
  have hDil : Measurable (dilate r) := (continuous_dilate_fixed _).measurable
  have hImage : (R ∘ dilate r) ∘ PlanarPoissonSample.configuration =
      PlanarPoissonSample.imageConfiguration B T hBb := by
    funext x
    apply ext_measure
    change ((PlanarPoissonSample.atoms x).map F).restrict U=
      ∑ i : Fin 1,((PlanarPoissonSample.atoms x).restrict (B i)).map (T i)
    rw [Measure.restrict_map hF hU,Fin.sum_univ_one]
  apply ProbabilityMeasure.toMeasure_injective
  change ((PlanarPoissonSample.law.map PlanarPoissonSample.configuration).map (dilate r)).map R=_
  rw [Measure.map_map hR hDil,
    Measure.map_map (hR.comp hDil) PlanarPoissonSample.continuous_configuration.measurable,hImage,
    PlanarPoissonSample.map_law_imageConfiguration hB hBb hT]
  have hL := unitWindowImageLaw_eq_poissonLaw_of_disjoint hB hBb hT hDis
  rw [hL]
  congr 2
  rw [Fin.sum_univ_one]
  change ((volume : Measure ℂ).restrict S).map F=_
  rw [← Measure.restrict_map hF hU,volume_map_positiveSmul,Measure.restrict_smul]
  have hScale : (((r:ℝ)^2)⁻¹)=(p:ℝ) := by
    change (((Real.sqrt (p:ℝ))⁻¹)^2)⁻¹=_
    rw [inv_pow,inv_inv,Real.sq_sqrt p.property.le]
  rw [hScale]
  ext B hB
  rw [Measure.smul_apply,Measure.smul_apply]
  rfl

theorem restrictSpectralViews_duplicateParentSpectrum_withSuperposedSpectrum {I : Type*} [Fintype I]
    (U : Set ℂ) (q : I → PlanarVagueMeasure) :
    restrictSpectralViews U (duplicateParentSpectrum (withSuperposedSpectrum q))=
      duplicateParentSpectrum (withSuperposedSpectrum (restrictSpectralViews U q)) := by
  have hSum : (superpose q).restrict U=superpose (restrictSpectralViews U q) := by
    apply ext_measure
    apply Measure.ext
    intro B hB
    change (∑ i,(q i).measure).restrict U B=(∑ i,(q i).measure.restrict U) B
    rw [Measure.restrict_apply hB,Measure.finsetSum_apply,Measure.finsetSum_apply]
    simp_rw [Measure.restrict_apply hB]
  funext c
  cases c with
  | none => exact hSum
  | some c =>
    cases c with
    | none => exact hSum
    | some _ => rfl

theorem map_proportionalRingOpenPartitionPoissonLaw_restrict_eq_finite {I : Type*} [Fintype I]
    (p : I → Ioi (0:ℝ)) {U : Set ℂ} (hU : MeasurableSet U) (hUb : Bornology.IsBounded U) :
    let : IsFiniteMeasure ((volume : Measure ℂ).restrict U) :=
      isFiniteMeasure_restrict.mpr (FinitePlanarPoisson.boundedWindow_volume_lt_top hUb).ne
    (proportionalRingOpenPartitionPoissonLaw p).map (restrictSpectralViews U)=
      (independentPlanarLaws (fun i ↦ FinitePlanarPoisson.law
        ((p i:ℝ).toNNReal • (volume : Measure ℂ).restrict U))).map
          (duplicateParentSpectrum ∘ withSuperposedSpectrum) := by
  intro _
  let V := restrictSpectralViews (C:=I) U
  let F := duplicateParentSpectrum ∘ withSuperposedSpectrum (I:=I)
  have hV : Measurable V := measurable_restrictSpectralViews hU
  have hR : Measurable (restrictSpectralViews (C:=Option (Option I)) U) := measurable_restrictSpectralViews hU
  have hF : Measurable F := (continuous_duplicateParentSpectrum.comp continuous_withSuperposedSpectrum).measurable
  apply ProbabilityMeasure.toMeasure_injective
  change (((independentProportionalPlanarPoissonLaw p : Measure (I → PlanarVagueMeasure)).map F).map
    (restrictSpectralViews U))=_
  rw [Measure.map_map hR hF]
  have he : restrictSpectralViews U ∘ F=F ∘ V :=
    funext (restrictSpectralViews_duplicateParentSpectrum_withSuperposedSpectrum U)
  rw [he,← Measure.map_map hF hV]
  congr 1
  change (Measure.pi (fun i ↦ (proportionalPlanarPoissonLaw (p i) : Measure PlanarVagueMeasure))).map
    (fun q i ↦ (q i).restrict U)=_
  rw [Measure.pi_map_pi (fun _ ↦ (PlanarVagueMeasure.measurable_restrict hU).aemeasurable)]
  congr 1
  funext i
  exact congrArg (fun q : ProbabilityMeasure PlanarVagueMeasure ↦ (q : Measure PlanarVagueMeasure))
    (map_proportionalPlanarPoissonLaw_restrict_eq_finite (p i) hU hUb)

end NHBandPoisson
