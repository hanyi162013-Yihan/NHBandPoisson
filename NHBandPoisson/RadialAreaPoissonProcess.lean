module

public import NHBandPoisson.PoissonRadialAreaCoordinates
public import NHBandPoisson.PoissonPointProcessLimit
public import NHBandPoisson.PlanarVagueMeasureEmbedding

/-! The radial areas of unfolded eigenvalues form a point process on
the nonnegative real axis. The limiting process has unit linear rate. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped Topology ENNReal NNReal

namespace NHBandPoisson

def radialAreaLebesgue : Measure ℝ := (volume : Measure ℝ).restrict (Ici 0)

instance : SigmaFinite radialAreaLebesgue := by
  unfold radialAreaLebesgue
  infer_instance

def radialAreaConfiguration : PlanarVagueMeasure → PlanarVagueMeasure :=
  PlanarVagueMeasure.mapProper isProperMap_radialAreaComplex

theorem continuous_radialAreaConfiguration : Continuous radialAreaConfiguration :=
  PlanarVagueMeasure.continuous_mapProper isProperMap_radialAreaComplex

def unitRadialAreaPoissonLaw : ProbabilityMeasure PlanarVagueMeasure :=
  unitPlanarPoissonLaw.map radialAreaConfiguration

def radialAreaSpectralPointProcessLaw {W L : ℕ} (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ]
    (s : ℝ) (z : ℂ) : ProbabilityMeasure PlanarVagueMeasure :=
  (scaledBandSpectralPointProcessLaw μ s z).map radialAreaConfiguration

theorem radialAreaSpectralPointProcessLaw_toMeasure {W L : ℕ} (μ : Measure (BandMatrix W L))
    [IsProbabilityMeasure μ] (s : ℝ) (z : ℂ) :
    (radialAreaSpectralPointProcessLaw μ s z : Measure PlanarVagueMeasure)=
      μ.map (fun A ↦ PlanarVagueMeasure.ofFinite
        (fun j ↦ radialAreaComplex ((s:ℂ)*(orderedEigenvalues A j-z)))) := by
  let F (A : BandMatrix W L) (j : Fin (Fintype.card (Site W L))) := (s:ℂ)*(orderedEigenvalues A j-z)
  have hF : Measurable F := Measurable.of_eval fun j ↦
    ((measurable_orderedEigenvalues.eval (a:=j)).sub_const z).const_mul _
  change (μ.map (PlanarVagueMeasure.ofFinite ∘ F)).map radialAreaConfiguration=_
  rw [Measure.map_map continuous_radialAreaConfiguration.measurable
    (PlanarVagueMeasure.continuous_ofFinite.measurable.comp hF)]
  congr 1
  funext A
  exact PlanarVagueMeasure.mapProper_ofFinite isProperMap_radialAreaComplex (F A)

theorem tendsto_radialAreaSpectralPointProcessLaw
    (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) [∀ W L,IsProbabilityMeasure (μ W L)]
    (W L : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (h : Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (μ (W n) (L n)) (s n) (z n))
      atTop (𝓝 unitPlanarPoissonLaw)) :
    Tendsto (fun n ↦ radialAreaSpectralPointProcessLaw (μ (W n) (L n)) (s n) (z n))
      atTop (𝓝 unitRadialAreaPoissonLaw) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h continuous_radialAreaConfiguration

theorem isBounded_radialArea_preimage {B : Set ℝ} (hB : Bornology.IsBounded B) :
    Bornology.IsBounded (radialArea ⁻¹' B) := by
  obtain ⟨R,hR,hSub⟩ := hB.subset_ball_lt 0 (0:ℝ)
  refine (isBounded_closedBall : Bornology.IsBounded (closedBall (0:ℂ) (Real.sqrt (R/Real.pi)))).subset ?_
  rw [← radialArea_preimage_Iic hR.le]
  intro z hz
  have h := mem_ball.mp (hSub hz)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (radialArea_nonneg z)] at h
  exact h.le

theorem radialAreaLebesgue_apply {B : Set ℝ} (hB : MeasurableSet B) :
    radialAreaLebesgue B=volume (radialArea ⁻¹' B) := by
  rw [radialAreaLebesgue,← volume_map_radialArea,Measure.map_apply continuous_radialArea.measurable hB]

def radialAreaObservationCounts {I : Type*} (B : I → Set ℝ) (p : PlanarVagueMeasure) (i : I) : ℕ :=
  ⌊(p.measure (Complex.re ⁻¹' (B i))).toReal⌋₊

theorem measurable_radialAreaObservationCounts {I : Type*} (B : I → Set ℝ)
    (hB : ∀ i,MeasurableSet (B i)) : Measurable (radialAreaObservationCounts B) := by
  apply Measurable.of_eval
  intro i
  have hMass := (Measure.measurable_coe
    (Complex.continuous_re.measurable (hB i))).comp PlanarVagueMeasure.measurableEmbedding_measure.measurable
  exact hMass.ennreal_toReal.nat_floor

theorem unitRadialAreaPoissonLaw_counts {I : Type*} [Fintype I] (B : I → Set ℝ)
    (hB : ∀ i,MeasurableSet (B i)) :
    (unitRadialAreaPoissonLaw : Measure PlanarVagueMeasure).map (radialAreaObservationCounts B)=
      PlanarPoissonSample.borelWindowCountVectorLaw (fun i ↦ radialArea ⁻¹' (B i)) := by
  change ((PlanarPoissonSample.law.map PlanarPoissonSample.configuration).map radialAreaConfiguration).map
    (radialAreaObservationCounts B)=_
  rw [Measure.map_map (measurable_radialAreaObservationCounts B hB) continuous_radialAreaConfiguration.measurable,
    Measure.map_map ((measurable_radialAreaObservationCounts B hB).comp continuous_radialAreaConfiguration.measurable)
      PlanarPoissonSample.continuous_configuration.measurable]
  unfold PlanarPoissonSample.borelWindowCountVectorLaw
  congr 1
  funext x i
  change ⌊(((PlanarPoissonSample.atoms x).map radialAreaComplex) (Complex.re ⁻¹' (B i))).toReal⌋₊=
    ⌊(PlanarPoissonSample.atoms x (radialArea ⁻¹' (B i))).toReal⌋₊
  rw [Measure.map_apply isProperMap_radialAreaComplex.continuous.measurable
    (Complex.continuous_re.measurable (hB i))]
  rfl

theorem unitRadialAreaPoissonLaw_counts_eq_product {I : Type*} [Fintype I] (B : I → Set ℝ)
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i))
    (hDis : ∀ i j,i≠j → radialAreaLebesgue (B i∩B j)=0) :
    (unitRadialAreaPoissonLaw : Measure PlanarVagueMeasure).map (radialAreaObservationCounts B)=
      Measure.pi (fun i ↦ poissonMeasure (radialAreaLebesgue (B i)).toNNReal) := by
  let U (i : I) := radialArea ⁻¹' (B i)
  have hU i : MeasurableSet (U i) := continuous_radialArea.measurable (hB i)
  have hUb i : Bornology.IsBounded (U i) := isBounded_radialArea_preimage (hBb i)
  have hUD i j (hij : i≠j) : volume (U i∩U j)=0 := by
    change volume (radialArea ⁻¹' (B i∩B j))=0
    rw [← radialAreaLebesgue_apply ((hB i).inter (hB j))]
    exact hDis i j hij
  rw [unitRadialAreaPoissonLaw_counts B hB,PlanarPoissonSample.borelWindowCountVectorLaw_eq_product hU hUb hUD]
  unfold planarPoissonWindowCountVectorLaw
  simp_rw [radialAreaLebesgue_apply (hB _),U]

theorem radialAreaLebesgue_Ioc {a b : ℝ} (ha : 0≤a) :
    radialAreaLebesgue (Ioc a b)=ENNReal.ofReal (b-a) := by
  have hSub : Ioc a b⊆Ici (0:ℝ) := fun _ hx ↦ ha.trans (mem_Ioc.mp hx).1.le
  rw [radialAreaLebesgue,Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr hSub,
    Real.volume_Ioc]

def radialAreaRay : Set ℂ := {z | 0≤z.re}∩{z | z.im=0}

theorem isClosed_radialAreaRay : IsClosed radialAreaRay :=
  (isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_eq Complex.continuous_im continuous_const)

theorem radialAreaConfiguration_measure_compl_ray (p : PlanarVagueMeasure) :
    (radialAreaConfiguration p).measure radialAreaRayᶜ=0 := by
  change p.measure.map radialAreaComplex radialAreaRayᶜ=0
  rw [Measure.map_apply isProperMap_radialAreaComplex.continuous.measurable isClosed_radialAreaRay.measurableSet.compl]
  have hEmpty : radialAreaComplex ⁻¹' radialAreaRayᶜ=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact hz ⟨radialArea_nonneg z,Complex.ofReal_im (radialArea z)⟩
  rw [hEmpty,measure_empty]

theorem ae_unitRadialAreaPoissonLaw_measure_compl_ray :
    ∀ᵐ p ∂(unitRadialAreaPoissonLaw : Measure PlanarVagueMeasure),p.measure radialAreaRayᶜ=0 := by
  change ∀ᵐ p ∂((unitPlanarPoissonLaw : Measure PlanarVagueMeasure).map radialAreaConfiguration),
    p.measure radialAreaRayᶜ=0
  refine (ae_map_iff continuous_radialAreaConfiguration.measurable.aemeasurable ?_).mpr
    (ae_of_all _ radialAreaConfiguration_measure_compl_ray)
  exact (measurableSet_eq_fun
    ((Measure.measurable_coe isClosed_radialAreaRay.measurableSet.compl).comp
      PlanarVagueMeasure.measurableEmbedding_measure.measurable) measurable_const)

end NHBandPoisson
