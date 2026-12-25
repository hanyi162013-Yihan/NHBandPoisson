module

public import NHBandPoisson.FinitePlanarPoissonRestriction

/-! Restrict a finite configuration to several windows and apply
a Borel map to the point locations in each window. -/

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal CompactlySupported BigOperators

namespace NHBandPoisson.FinitePlanarPoisson

noncomputable section

def mapLocations (T : ℂ→ℂ) (p : State) : State :=
  (p.1,fun j ↦ T (p.2 j))

theorem measurable_mapLocations {T : ℂ→ℂ} (hT : Measurable T) : Measurable (mapLocations T) :=
  measurable_fst.prodMk (Measurable.of_eval fun j ↦ hT.comp ((measurable_pi_apply j).comp measurable_snd))

theorem measure_configuration_mapLocations {T : ℂ→ℂ} (hT : Measurable T) (p : State) :
    (configuration (mapLocations T p)).measure=(configuration p).measure.map T := by
  rw [measure_configuration,measure_configuration,Measure.map_finset_sum hT.aemeasurable]
  simp only [mapLocations,Measure.map_dirac' hT]

variable {I : Type*} [Fintype I]

def windowImageTest (B : I→Set ℂ) (T : I→ℂ→ℂ) (f : ℂ→ℝ) (z : ℂ) : ℝ :=
  ∑ i,(B i).indicator (fun w ↦ f (T i w)) z

theorem measurable_windowImageTest {B : I→Set ℂ} {T : I→ℂ→ℂ} {f : ℂ→ℝ}
    (hB : ∀ i,MeasurableSet (B i)) (hT : ∀ i,Measurable (T i)) (hf : Measurable f) :
    Measurable (windowImageTest B T f) :=
  Finset.univ.measurable_fun_sum fun i _ ↦ (hf.comp (hT i)).indicator (hB i)

theorem windowImageTest_nonneg (B : I→Set ℂ) (T : I→ℂ→ℂ) {f : ℂ→ℝ} (hf : ∀ z,0≤f z) (z : ℂ) :
    0≤windowImageTest B T f z :=
  Finset.sum_nonneg fun i _ ↦ indicator_nonneg (fun w _ ↦ hf (T i w)) z

def windowImageStates (B : I→Set ℂ) (T : I→ℂ→ℂ) (p : State) (i : I) : State :=
  mapLocations (T i) (restrictState (B i) p)

def windowImageConfiguration (B : I→Set ℂ) (T : I→ℂ→ℂ) (p : State) : PlanarVagueMeasure :=
  PlanarVagueMeasure.finiteSum (fun i ↦ configuration (windowImageStates B T p i))

theorem measurable_windowImageStates {B : I→Set ℂ} {T : I→ℂ→ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hT : ∀ i,Measurable (T i)) :
    Measurable (windowImageStates B T) :=
  Measurable.of_eval fun i ↦ (measurable_mapLocations (hT i)).comp (measurable_restrictState (hB i))

private theorem continuous_assembleConfigurations :
    Continuous (fun x : I→State ↦ PlanarVagueMeasure.finiteSum (fun i ↦ configuration (x i))) :=
  PlanarVagueMeasure.continuous_finiteSum.comp
    (continuous_pi fun i ↦ continuous_configuration.comp (continuous_apply i))

theorem measurable_windowImageConfiguration {B : I→Set ℂ} {T : I→ℂ→ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hT : ∀ i,Measurable (T i)) :
    Measurable (windowImageConfiguration B T) :=
  continuous_assembleConfigurations.measurable.comp (measurable_windowImageStates hB hT)

theorem measure_windowImageConfiguration {B : I→Set ℂ} {T : I→ℂ→ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hT : ∀ i,Measurable (T i)) (p : State) :
    (windowImageConfiguration B T p).measure=∑ i,((configuration p).measure.restrict (B i)).map (T i) := by
  change (∑ i,(configuration (mapLocations (T i) (restrictState (B i) p))).measure)=_
  apply Finset.sum_congr rfl
  intro i _
  rw [measure_configuration_mapLocations (hT i),measure_configuration_restrictState (hB i)]

private theorem testIntegral_windowImageState {B : Set ℂ} (hB : MeasurableSet B)
    {T : ℂ→ℂ} (hT : Measurable T) (p : State) (f : C_c(ℂ,ℝ)) :
    PlanarVagueMeasure.testIntegral f (configuration (mapLocations T (restrictState B p)))=
      ∑ j∈Finset.range p.1,B.indicator (fun w ↦ f (T w)) (p.2 j) := by
  have hf : Measurable (fun w : ℂ ↦ f w) := f.continuous.measurable
  rw [PlanarVagueMeasure.testIntegral,measure_configuration_mapLocations hT,
    measure_configuration_restrictState hB,integral_map hT.aemeasurable hf.aestronglyMeasurable]
  change (∫ w,f (T w) ∂(configuration p).measure.restrict B)=_
  rw [← integral_indicator hB,measure_configuration,
    integral_finsetSum_measure (fun _ _ ↦ integrable_dirac enorm_lt_top)]
  simp only [integral_dirac]

theorem laplace_windowImageConfiguration {B : I→Set ℂ} {T : I→ℂ→ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hT : ∀ i,Measurable (T i)) (p : State) (f : PlanarLaplaceTest) :
    (PlanarVagueMeasure.laplace (windowImageConfiguration B T p) f:ℝ)=
      stateLaplace (windowImageTest B T f.val) p := by
  change Real.exp (-PlanarVagueMeasure.testIntegral f.val
    (PlanarVagueMeasure.finiteSum (fun i ↦ configuration (mapLocations (T i) (restrictState (B i) p)))))=_
  rw [PlanarVagueMeasure.testIntegral_finiteSum]
  simp_rw [testIntegral_windowImageState (hB _) (hT _),stateLaplace,windowImageTest]
  rw [Finset.sum_comm]

def windowImageLaw (σ : Measure ℂ) [IsFiniteMeasure σ]
    {B : I→Set ℂ} {T : I→ℂ→ℂ} (hB : ∀ i,MeasurableSet (B i)) (hT : ∀ i,Measurable (T i)) :
    ProbabilityMeasure PlanarVagueMeasure :=
  ⟨(stateLaw σ).map (windowImageConfiguration B T),
    (Measure.isProbabilityMeasure_map_iff (measurable_windowImageConfiguration hB hT).aemeasurable).mpr
      inferInstance⟩

theorem windowImageLaw_innerRegular (σ : Measure ℂ) [IsFiniteMeasure σ]
    {B : I→Set ℂ} {T : I→ℂ→ℂ} (hB : ∀ i,MeasurableSet (B i)) (hT : ∀ i,Measurable (T i)) :
    (windowImageLaw σ hB hT:Measure PlanarVagueMeasure).InnerRegularWRT IsCompact IsOpen := by
  change ((stateLaw σ).map (windowImageConfiguration B T)).InnerRegularWRT IsCompact IsOpen
  let A (p : I→State) := PlanarVagueMeasure.finiteSum (fun i ↦ configuration (p i))
  have hA : Continuous A := continuous_assembleConfigurations
  change ((stateLaw σ).map (A ∘ windowImageStates B T)).InnerRegularWRT IsCompact IsOpen
  rw [← Measure.map_map hA.measurable (measurable_windowImageStates hB hT)]
  exact PlanarVagueMeasure.innerRegular_map_continuous _ hA

theorem integral_windowImageLaw_laplace (σ : Measure ℂ) [IsFiniteMeasure σ]
    {B : I→Set ℂ} {T : I→ℂ→ℂ} (hB : ∀ i,MeasurableSet (B i)) (hT : ∀ i,Measurable (T i))
    (f : PlanarLaplaceTest) :
    (∫ p,(PlanarVagueMeasure.laplace p f:ℝ) ∂windowImageLaw σ hB hT)=
      Real.exp (-(∫ z,1-Real.exp (-windowImageTest B T f.val z) ∂σ)) := by
  have hL : Continuous (fun p : PlanarVagueMeasure ↦ (PlanarVagueMeasure.laplace p f:ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply f).comp PlanarVagueMeasure.continuous_laplace)
  change (∫ p,(PlanarVagueMeasure.laplace p f:ℝ) ∂(stateLaw σ).map (windowImageConfiguration B T))=_
  rw [integral_map (measurable_windowImageConfiguration hB hT).aemeasurable hL.aestronglyMeasurable]
  simp_rw [laplace_windowImageConfiguration hB hT]
  have hMeas : Measurable (f.val:ℂ→ℝ) := f.val.continuous.measurable
  exact integral_stateLaplace σ (measurable_windowImageTest hB hT hMeas)
    (windowImageTest_nonneg B T f.property)

private theorem linearized_windowImageTest_of_disjoint {B : I→Set ℂ} (T : I→ℂ→ℂ) (f : ℂ→ℝ)
    (hDis : Pairwise fun i j ↦ Disjoint (B i) (B j)) (z : ℂ) :
    1-Real.exp (-windowImageTest B T f z)=
      ∑ i,(B i).indicator (fun w ↦ 1-Real.exp (-f (T i w))) z := by
  classical
  by_cases h : ∃ i,z∈B i
  · obtain ⟨i,hi⟩ := h
    have hOnly (j : I) (hj : j≠i) : z∉B j :=
      fun hz ↦ Set.disjoint_left.mp (hDis hj) hz hi
    have hOne : windowImageTest B T f z=f (T i z) := by
      unfold windowImageTest
      rw [Finset.sum_eq_single i]
      · exact indicator_of_mem hi _
      · exact fun j _ hj ↦ indicator_of_notMem (hOnly j hj) _
      · simp
    rw [hOne,Finset.sum_eq_single i]
    · exact (indicator_of_mem hi (fun w ↦ 1-Real.exp (-f (T i w)))).symm
    · exact fun j _ hj ↦ indicator_of_notMem (hOnly j hj) _
    · simp
  · have hNone (i : I) : z∉B i := fun hi ↦ h ⟨i,hi⟩
    simp [windowImageTest,hNone]

set_option maxHeartbeats 1450000 in
/-- For disjoint source windows the superposed image process is again
Poisson. Its intensity is the sum of the image intensities. -/
theorem windowImageLaw_eq_poissonLaw_of_disjoint (σ : Measure ℂ) [IsFiniteMeasure σ]
    {B : I→Set ℂ} {T : I→ℂ→ℂ} (hB : ∀ i,MeasurableSet (B i)) (hT : ∀ i,Measurable (T i))
    (hDis : Pairwise fun i j ↦ Disjoint (B i) (B j)) :
    windowImageLaw σ hB hT=law (∑ i, (σ.restrict (B i)).map (T i)) := by
  let τ (i : I) := (σ.restrict (B i)).map (T i)
  apply PlanarVagueMeasure.probabilityMeasure_eq_of_laplace_of_innerRegular
    (windowImageLaw_innerRegular σ hB hT) (law_innerRegular (∑ i,τ i))
  intro f
  rw [integral_windowImageLaw_laplace,integral_law_laplace]
  let g (z : ℂ) := 1-Real.exp (-f.val z)
  have hg : Measurable g := measurable_const.sub (Real.continuous_exp.measurable.comp f.val.continuous.measurable.neg)
  have hg₀ (z : ℂ) : 0≤g z :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (f.property z)))
  have hg₁ (z : ℂ) : g z≤1 := sub_le_self _ (Real.exp_nonneg _)
  have hgi (i : I) : Integrable g (τ i) :=
    Integrable.of_bound hg.aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (hg₀ z)]; exact hg₁ z)
  let G (i : I) := (B i).indicator (fun w ↦ g (T i w))
  have hGi (i : I) : Integrable (G i) σ := by
    apply Integrable.of_bound ((hg.comp (hT i)).indicator (hB i)).aestronglyMeasurable 1
    apply ae_of_all
    intro z
    change ‖G i z‖≤1
    by_cases hz : z∈B i
    · rw [show G i z=g (T i z) from indicator_of_mem hz _,Real.norm_of_nonneg (hg₀ _)]
      exact hg₁ _
    · rw [show G i z=0 from indicator_of_notMem hz _,norm_zero]
      exact zero_le_one
  have he (z : ℂ) : 1-Real.exp (-windowImageTest B T f.val z)=∑ i,G i z :=
    linearized_windowImageTest_of_disjoint T f.val hDis z
  simp_rw [he]
  congr 2
  change (∫ z,∑ i,G i z ∂σ)=∫ z,g z ∂∑ i,τ i
  rw [integral_finsetSum _ (fun i _ ↦ hGi i),integral_finsetSum_measure (fun i _ ↦ hgi i)]
  apply Finset.sum_congr rfl
  intro i _
  change (∫ z,(B i).indicator (fun w ↦ g (T i w)) z ∂σ)=
    ∫ z,g z ∂(σ.restrict (B i)).map (T i)
  rw [integral_indicator (hB i),integral_map (hT i).aemeasurable hg.aestronglyMeasurable]

end

end NHBandPoisson.FinitePlanarPoisson
