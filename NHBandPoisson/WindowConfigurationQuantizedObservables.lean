module

public import NHBandPoisson.FiniteConfigurationQuantization
public import NHBandPoisson.FinitePoissonStateCount
public import NHBandPoisson.ProbabilityBoundedTestVariation
public import NHBandPoisson.CutPathWindowCountProjection

/-! The expected error for a bounded observable of point locations is
controlled by a count-vector error and the expected motion within
the observation cells. -/

@[expose] public section

open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators

namespace NHBandPoisson

open FinitePlanarPoisson PlanarVagueMeasure

theorem borelWindowCountVector_configuration {I : Type*} {B : I→Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (p : State) :
    borelWindowCountVector B (configuration p)=
      fun i ↦ finitePointWindowCount (fun j : Finset.range p.1 ↦ p.2 j.val) (B i) := by
  funext i
  change ⌊((ofFinite (fun j : Finset.range p.1 ↦ p.2 j.val)).measure (B i)).toReal⌋₊=_
  rw [measure_ofFinite_eq_windowCount _ (hB i),ENNReal.toReal_natCast,Nat.floor_natCast]

theorem borelWindowCountVector_windowState {I J : Type*} [Fintype J] {B : I→Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) {U : Set ℂ} (hU : MeasurableSet U) (hSub : ∀ i,B i⊆U) (x : J→ℂ) :
    borelWindowCountVector B (configuration (windowState U x))=
      fun i ↦ finitePointWindowCount x (B i) := by
  funext i
  change ⌊((configuration (windowState U x)).measure (B i)).toReal⌋₊=_
  rw [measure_configuration_windowState_eq_restrict U hU x,Measure.restrict_apply (hB i),
    inter_eq_left.mpr (hSub i),measure_ofFinite_eq_windowCount _ (hB i),ENNReal.toReal_natCast,Nat.floor_natCast]

private theorem integrable_of_unitBounds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {F : Ω→ℝ} (hF : Measurable F) (hBound : ∀ x,F x∈Icc (0:ℝ) 1) :
    Integrable F μ :=
  Integrable.of_bound hF.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hBound x).1]; exact (hBound x).2)

theorem abs_integral_configuration_sub_quantized_le {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p : Ω→State} (hp : Measurable p)
    (hN : Integrable (fun ω ↦ ((p ω).1:ℝ)) μ) {B : I→Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i))
    (hDis : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hCover : ∀ᵐ ω ∂μ,∀ j∈Finset.range (p ω).1,∃ i,(p ω).2 j∈B i)
    (a : I→ℂ) {r : ℝ} (hNear : ∀ i z,z∈B i → ‖z-a i‖≤r)
    {F : PlanarVagueMeasure→ℝ} (hF : Measurable F) (hBound : ∀ x,F x∈Icc (0:ℝ) 1)
    {K : ℝ} (hLip : LocationLipschitz.{0} F K) (hK : 0≤K) :
    |(∫ ω,F (configuration (p ω)) ∂μ)-
      (∫ ω,F (quantized a (borelWindowCountVector B (configuration (p ω)))) ∂μ)|≤
      K*r*(∫ ω,((p ω).1:ℝ) ∂μ) := by
  let f (ω : Ω) := F (configuration (p ω))
  let g (ω : Ω) := F (quantized a (borelWindowCountVector B (configuration (p ω))))
  have hConfig := continuous_configuration.measurable.comp hp
  have hFi : Integrable f μ := integrable_of_unitBounds μ (hF.comp hConfig) (fun _ ↦ hBound _)
  have hGi : Integrable g μ := integrable_of_unitBounds μ
    (hF.comp ((measurable_quantized a).comp ((measurable_borelWindowCountVector hB hBb).comp hConfig)))
    (fun _ ↦ hBound _)
  change |(∫ ω,f ω ∂μ)-(∫ ω,g ω ∂μ)|≤_
  rw [← integral_sub hFi hGi,← Real.norm_eq_abs,← integral_const_mul]
  apply norm_integral_le_of_norm_le (hN.const_mul (K*r))
  filter_upwards [hCover] with ω hω
  rw [Real.norm_eq_abs]
  change |F (configuration (p ω))-
    F (quantized a (borelWindowCountVector B (configuration (p ω))))|≤K*r*((p ω).1:ℝ)
  rw [borelWindowCountVector_configuration hB]
  exact abs_observable_sub_quantized_state_le hLip hK (p ω) a hDis hω hNear

set_option maxHeartbeats 1800000 in
theorem abs_integral_finiteWindowConfiguration_sub_poisson_le_of_counts
    {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω→J→ℂ} (hX : Measurable X)
    {U : Set ℂ} (hU : MeasurableSet U) (hUb : Bornology.IsBounded U)
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hSub : ∀ i,B i⊆U)
    (hDis : Pairwise fun i j ↦ Disjoint (B i) (B j)) (hCover : U⊆⋃ i,B i)
    (a : I→ℂ) {r : ℝ} (hNear : ∀ i z,z∈B i → ‖z-a i‖≤r)
    {ε : ℝ} (hVar : ∀ S : Set (I→ℕ),
      |(μ.map (fun ω i ↦ finitePointWindowCount (X ω) (B i))).real S-
        (PlanarPoissonSample.borelWindowCountVectorLaw B).real S|≤ε)
    {F : PlanarVagueMeasure→ℝ} (hF : Measurable F) (hBound : ∀ x,F x∈Icc (0:ℝ) 1)
    {K : ℝ} (hLip : LocationLipschitz.{0} F K) (hK : 0≤K) :
    |(∫ ω,F (configuration (windowState U (X ω))) ∂μ)-
      (∫ y,F y ∂windowLaw U hUb)|≤
      ε+K*r*((∫ ω,(finitePointWindowCount (X ω) U:ℝ) ∂μ)+volume.real U) := by
  let ρ := (volume : Measure ℂ).restrict U
  let : IsFiniteMeasure ρ := ⟨by
    unfold ρ
    rw [Measure.restrict_apply_univ]
    exact boundedWindow_volume_lt_top hUb⟩
  let p (ω : Ω) := windowState U (X ω)
  let count := borelWindowCountVector B ∘ configuration
  let g := F ∘ quantized a
  have hp : Measurable p := (measurable_windowState hU).comp hX
  have hBb (i : I) : Bornology.IsBounded (B i) := hUb.subset (hSub i)
  have hCountV := measurable_borelWindowCountVector hB hBb
  have hCount : Measurable count := hCountV.comp continuous_configuration.measurable
  have hg : Measurable g := hF.comp (measurable_quantized a)
  have hAct (ω : Ω) (j : ℕ) (hj : j∈Finset.range (p ω).1) : ∃ i,(p ω).2 j∈B i :=
    Set.mem_iUnion.mp (hCover (windowState_marks_mem U (X ω) hj))
  have hCounts : Integrable (fun ω ↦ ((p ω).1:ℝ)) μ := by
    simpa only [p,windowState_count] using integrable_finitePointWindowCount_real μ hX hU
  have hObs := abs_integral_configuration_sub_quantized_le μ hp hCounts hB hBb hDis
    (ae_of_all μ hAct) a hNear hF hBound hLip hK
  change |(∫ ω,F (configuration (p ω)) ∂μ)-(∫ ω,g ((count ∘ p) ω) ∂μ)|≤_ at hObs
  rw [← integral_map (hCount.comp hp).aemeasurable hg.aestronglyMeasurable] at hObs
  have hProjection : μ.map (count ∘ p)=μ.map (fun ω i ↦ finitePointWindowCount (X ω) (B i)) := by
    congr 1
    funext ω
    exact borelWindowCountVector_windowState hB hU hSub (X ω)
  rw [hProjection] at hObs
  simp only [p,windowState_count] at hObs
  have hPcover : ∀ᵐ q : State ∂stateLaw ρ,∀ j∈Finset.range q.1,∃ i,q.2 j∈B i := by
    have hρU : ρ Uᶜ=0 := by
      unfold ρ
      rw [Measure.restrict_apply hU.compl,compl_inter_self,measure_empty]
    exact (ae_stateLaw_activeMarks_mem ρ hρU).mono fun q hq j hj ↦ Set.mem_iUnion.mp (hCover (hq j hj))
  have hPoi := abs_integral_configuration_sub_quantized_le (stateLaw ρ) measurable_id
    (integrable_stateLaw_count ρ) hB hBb hDis hPcover a hNear hF hBound hLip hK
  change |(∫ q,F (configuration q) ∂stateLaw ρ)-(∫ q,g (count q) ∂stateLaw ρ)|≤
    K*r*(∫ q : State,(q.1:ℝ) ∂stateLaw ρ) at hPoi
  rw [← integral_map continuous_configuration.measurable.aemeasurable hF.aestronglyMeasurable,
    ← integral_map hCount.aemeasurable hg.aestronglyMeasurable,integral_stateLaw_count] at hPoi
  have hPoissonProjection : (stateLaw ρ).map count=PlanarPoissonSample.borelWindowCountVectorLaw B := by
    unfold count
    rw [← Measure.map_map hCountV continuous_configuration.measurable]
    exact PlanarPoissonSample.map_windowLaw_borelWindowCountVector hB hU hUb hSub
  have hρV : ρ.real univ=volume.real U := by
    unfold ρ
    rw [measureReal_def,Measure.restrict_apply_univ]
    rfl
  rw [hPoissonProjection,hρV] at hPoi
  let ν := μ.map (fun ω i ↦ finitePointWindowCount (X ω) (B i))
  let τ := PlanarPoissonSample.borelWindowCountVectorLaw B
  have hνm : Measurable (fun ω i ↦ finitePointWindowCount (X ω) (B i)) :=
    Measurable.of_eval fun i ↦ measurable_finitePointWindowCount hX (hB i)
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hνm.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure τ := PlanarPoissonSample.isProbabilityMeasure_borelWindowCountVectorLaw hB
  have hMid := abs_integral_sub_le_of_probabilityVariation (μ:=ν) (ν:=τ)
    (fun S _ ↦ hVar S) hg (fun _ ↦ hBound _)
  let v₁ := ∫ ω,F (configuration (windowState U (X ω))) ∂μ
  let v₂ := ∫ k,g k ∂ν
  let v₃ := ∫ k,g k ∂τ
  let v₄ := ∫ y,F y ∂windowLaw U hUb
  change |v₁-v₂|≤_ at hObs
  change |v₂-v₃|≤_ at hMid
  change |v₄-v₃|≤_ at hPoi
  rw [abs_sub_comm v₄ v₃] at hPoi
  have h₁ := abs_sub_le v₁ v₂ v₄
  have h₂ := abs_sub_le v₂ v₃ v₄
  change |v₁-v₄|≤_
  linarith only [hObs,hMid,hPoi,h₁,h₂,show
    K*r*((∫ ω,(finitePointWindowCount (X ω) U:ℝ) ∂μ)+volume.real U)=
      K*r*(∫ ω,(finitePointWindowCount (X ω) U:ℝ) ∂μ)+K*r*volume.real U by ring]

end NHBandPoisson
