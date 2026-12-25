module

public import NHBandPoisson.GinibreProcessWindowLimit
public import NHBandPoisson.MeasureTotalVariationMapProduct
public import NHBandPoisson.MeasureTotalVariationBoundedIntegral

/-! Local convergence in total variation determines a global vague limit.
Continuous cutoffs recover its restrictions to arbitrary bounded Borel sets. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped CompactlySupported ENNReal Topology

namespace NHBandPoisson

theorem tendsto_integral_of_tvDist_tendsto_zero {X : Type*} [MeasurableSpace X]
    (μ : ℕ→Measure X) (ν : Measure X) [∀ n,IsFiniteMeasure (μ n)] [IsFiniteMeasure ν]
    (h : Tendsto (fun n ↦ tvDist (μ n) ν) atTop (𝓝 0))
    {f : X→ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x,|f x|≤M) :
    Tendsto (fun n ↦ ∫ x,f x ∂μ n) atTop (𝓝 (∫ x,f x ∂ν)) := by
  apply tendsto_iff_dist_tendsto_zero.2
  apply squeeze_zero (fun _ ↦ dist_nonneg) _ (by simpa only [mul_zero] using h.const_mul M)
  exact fun n ↦ by rw [Real.dist_eq]; exact abs_integral_sub_le_mul_tvDist_of_bound (μ n) ν hf hM

theorem probabilityMeasure_tendsto_of_tvDist_tendsto_zero
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ→ProbabilityMeasure X) (ν : ProbabilityMeasure X)
    (h : Tendsto (fun n ↦ tvDist (μ n:Measure X) (ν:Measure X)) atTop (𝓝 0)) :
    Tendsto μ atTop (𝓝 ν) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦
    tendsto_integral_of_tvDist_tendsto_zero (fun n ↦ (μ n:Measure X)) ν h f.continuous.measurable
      (fun x ↦ by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x)

private theorem planar_testIntegral_restrict_of_support (f : C_c(ℂ,ℝ)) (p : PlanarVagueMeasure)
    {D : Set ℂ} (hD : MeasurableSet D) (hf : Function.support f⊆D) :
    PlanarVagueMeasure.testIntegral f (p.restrict D)=PlanarVagueMeasure.testIntegral f p := by
  change (∫ z,f z ∂p.measure.restrict D)=∫ z,f z ∂p.measure
  rw [← integral_indicator hD]
  congr 1
  funext z
  by_cases hz : z∈D
  · rw [indicator_of_mem hz]
  · rw [indicator_of_notMem hz,notMem_support.mp (fun h ↦ hz (hf h))]

private theorem isTightMeasureSet_of_planarCoordinate_tendsto
    (P : ℕ→ProbabilityMeasure PlanarVagueMeasure)
    (h : ∀ i : PlanarVagueMeasure.VagueTestIndex,∃ Q : ProbabilityMeasure ℝ,
      Tendsto (fun n ↦ (P n).map (fun p ↦ PlanarVagueMeasure.vagueCoordinates p i)) atTop (𝓝 Q)) :
    IsTightMeasureSet { (μ : Measure PlanarVagueMeasure) | μ ∈ range P } := by
  classical
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2
  intro ε hε
  let I := PlanarVagueMeasure.VagueTestIndex
  obtain ⟨δ,hδ,hSum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' I
  let V := PlanarVagueMeasure.vagueCoordinates
  let F (i : I) (p : PlanarVagueMeasure) := V p i
  have hF (i : I) : Continuous (F i) := (continuous_apply i).comp PlanarVagueMeasure.continuous_vagueCoordinates
  have hCoord (i : I) : ∃ K : Set ℝ,IsCompact K ∧
      ∀ n,(P n:Measure PlanarVagueMeasure) ((F i) ⁻¹' Kᶜ)≤δ i := by
    obtain ⟨Q,hQ⟩ := h i
    let Qs (n : ℕ) := (P n).map (F i)
    have hCompact : IsCompact (insert Q (range Qs)) := hQ.isCompact_insert_range
    have hT := isTightMeasureSet_of_isCompact_closure
      (hCompact.of_isClosed_subset isClosed_closure (closure_minimal (subset_insert _ _) hCompact.isClosed))
    obtain ⟨K,hK,hKsmall⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hT
      (δ i) (hδ i)
    refine ⟨K,hK,fun n ↦ ?_⟩
    have h := hKsmall (Qs n:Measure ℝ) ⟨Qs n,mem_range_self n,rfl⟩
    rwa [ProbabilityMeasure.toMeasure_map,Measure.map_apply (hF i).measurable hK.isClosed.measurableSet.compl] at h
  choose K hK hSmall using hCoord
  let S := V ⁻¹' univ.pi K
  refine ⟨S,PlanarVagueMeasure.isClosedEmbedding_vagueCoordinates.isCompact_preimage
    (isCompact_univ_pi hK),?_⟩
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  have hCover : Sᶜ ⊆ ⋃ i,(F i) ⁻¹' (K i)ᶜ := by
    intro p hp
    simp only [S,mem_compl_iff,mem_preimage,mem_univ_pi,not_forall] at hp
    obtain ⟨i,hi⟩ := hp
    exact mem_iUnion.mpr ⟨i,hi⟩
  exact (((measure_mono hCover).trans (measure_iUnion_le _)).trans
    (ENNReal.tsum_le_tsum (fun i ↦ hSmall i n))).trans hSum.le

private theorem tvDist_tendsto_zero_planarWindow_of_weak_subsequence
    (P : ℕ→ProbabilityMeasure PlanarVagueMeasure)
    {s : ℕ→ℕ} (hs : Tendsto s atTop atTop)
    {ν : ProbabilityMeasure PlanarVagueMeasure} (hν : Tendsto (P ∘ s) atTop (𝓝 ν))
    (hLocal : ∀ {D : Set ℂ},MeasurableSet D → Bornology.IsBounded D →
      ∃ Q : ProbabilityMeasure PlanarVagueMeasure,
        Tendsto (fun n ↦ tvDist ((P n:Measure PlanarVagueMeasure).map (fun p ↦ p.restrict D))
          (Q:Measure PlanarVagueMeasure)) atTop (𝓝 0))
    {B : Set ℂ} (hB : MeasurableSet B) (hBound : Bornology.IsBounded B) :
    Tendsto (fun n ↦ tvDist ((P n:Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))
      ((ν:Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))) atTop (𝓝 0) := by
  obtain ⟨R,hR⟩ := hBound.subset_closedBall (0:ℂ)
  obtain ⟨m,hm⟩ := exists_nat_ge R
  let χ : PlanarLaplaceTest := ⟨planarRadiusCutoff m,fun z ↦ (planarRadiusCutoffValue_bounds m z).1⟩
  let W := fun p : PlanarVagueMeasure ↦ p.weightedShift χ 0
  let D := closedBall (0:ℂ) ((m:ℝ)+1)
  let U := fun p : PlanarVagueMeasure ↦ p.restrict D
  let T := fun p : PlanarVagueMeasure ↦ p.restrict B
  have hD : MeasurableSet D := measurableSet_closedBall
  have hχ₀ : ∀ z∉D,χ.val z=0 := fun _ hz ↦ planarRadiusCutoffValue_eq_zero m hz
  have hχ₁ : ∀ z∈B,χ.val z=1 := fun z hz ↦
    planarRadiusCutoffValue_eq_one m (closedBall_subset_closedBall hm (hR hz))
  have hW : Continuous W := PlanarVagueMeasure.continuous_weightedShift χ 0
  have hT := PlanarVagueMeasure.measurable_restrict hB
  have hU := PlanarVagueMeasure.measurable_restrict hD
  have hMap (ρ : Measure PlanarVagueMeasure) : (ρ.map U).map W=ρ.map W := by
    rw [Measure.map_map hW.measurable hU,show W ∘ U = W from (funext (weightedCutoff_comp_restrict χ hD hχ₀)).symm]
  have hMapB (ρ : Measure PlanarVagueMeasure) : (ρ.map W).map T=ρ.map T := by
    rw [Measure.map_map hT hW.measurable,show T ∘ W = T from funext (restrict_weightedCutoff χ hB hχ₁)]
  obtain ⟨Q,hQ⟩ := hLocal hD isBounded_closedBall
  have hWin : Tendsto (fun n ↦ tvDist ((P n:Measure PlanarVagueMeasure).map W)
      ((Q:Measure PlanarVagueMeasure).map W)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ ↦ tvDist_nonneg) _ hQ
    intro n
    rw [← hMap (P n)]
    exact tvDist_map_le_of_measurable ((P n:Measure PlanarVagueMeasure).map U) Q hW.measurable
  have hLim := probabilityMeasure_tendsto_of_tvDist_tendsto_zero (fun n ↦ (P n).map W) (Q.map W) hWin
  have hνW := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν hW
  have hAgree : (ν.map W : Measure PlanarVagueMeasure)=(Q.map W : Measure PlanarVagueMeasure) :=
    congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hνW (hLim.comp hs))
  apply squeeze_zero (fun _ ↦ tvDist_nonneg) _ hWin
  intro n
  change (ν:Measure PlanarVagueMeasure).map W=(Q:Measure PlanarVagueMeasure).map W at hAgree
  rw [← hMapB (P n),← hMapB ν,hAgree]
  exact tvDist_map_le_of_measurable ((P n:Measure PlanarVagueMeasure).map W)
    ((Q:Measure PlanarVagueMeasure).map W) hT

theorem exists_planarProcess_of_local_tvDist_tendsto_zero
    (P : ℕ→ProbabilityMeasure PlanarVagueMeasure)
    (hLocal : ∀ {D : Set ℂ},MeasurableSet D → Bornology.IsBounded D →
      ∃ Q : ProbabilityMeasure PlanarVagueMeasure,
        Tendsto (fun n ↦ tvDist ((P n:Measure PlanarVagueMeasure).map (fun p ↦ p.restrict D))
          (Q:Measure PlanarVagueMeasure)) atTop (𝓝 0)) :
    ∃ ν : ProbabilityMeasure PlanarVagueMeasure,Tendsto P atTop (𝓝 ν) ∧
      ∀ {B : Set ℂ},MeasurableSet B → Bornology.IsBounded B →
        Tendsto (fun n ↦ tvDist ((P n:Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))
          ((ν:Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))) atTop (𝓝 0) := by
  have hT : IsTightMeasureSet { (μ : Measure PlanarVagueMeasure) | μ ∈ range P } := by
    apply isTightMeasureSet_of_planarCoordinate_tendsto P
    intro i
    let f := rationalPlanarVagueTest i.1 i.2
    let D := tsupport f
    let F (p : PlanarVagueMeasure) := PlanarVagueMeasure.testIntegral f p
    let U := fun p : PlanarVagueMeasure ↦ p.restrict D
    have hD : MeasurableSet D := isClosed_closure.measurableSet
    have hF : Measurable F := (PlanarVagueMeasure.continuous_testIntegral f).measurable
    have hU := PlanarVagueMeasure.measurable_restrict hD
    have hMap (ρ : Measure PlanarVagueMeasure) : (ρ.map U).map F=ρ.map F := by
      rw [Measure.map_map hF hU,show F ∘ U=F from
        funext fun p ↦ planar_testIntegral_restrict_of_support f p hD (subset_tsupport _)]
    obtain ⟨Q,hQ⟩ := hLocal hD f.hasCompactSupport.isBounded
    refine ⟨Q.map F,probabilityMeasure_tendsto_of_tvDist_tendsto_zero _ _ ?_⟩
    apply squeeze_zero (fun _ ↦ tvDist_nonneg) _ hQ
    intro n
    change tvDist ((P n:Measure PlanarVagueMeasure).map F) ((Q:Measure PlanarVagueMeasure).map F)≤_
    rw [← hMap (P n)]
    exact tvDist_map_le_of_measurable ((P n:Measure PlanarVagueMeasure).map U) Q hF
  obtain ⟨ν,_,s,hs,hν⟩ := (isCompact_closure_of_isTightMeasureSet hT).tendsto_subseq
    (fun n ↦ subset_closure (mem_range_self n))
  have hB := @tvDist_tendsto_zero_planarWindow_of_weak_subsequence P s hs.tendsto_atTop ν hν hLocal
  refine ⟨ν,?_,hB⟩
  have hReg : (ν:Measure PlanarVagueMeasure).InnerRegularWRT IsCompact IsOpen := by
    intro U hU r hr
    obtain ⟨K,hKU,hK,hrK⟩ := innerRegular_isCompact_isClosed_measurableSet_of_finite
      (ν:Measure PlanarVagueMeasure) hU.measurableSet r hr
    exact ⟨K,hKU,hK.1,hrK⟩
  apply PlanarVagueMeasure.tendsto_of_laplace hReg
  intro f
  let D := tsupport f.val
  let V (p : PlanarVagueMeasure) := (PlanarVagueMeasure.laplace p f:ℝ)
  let U := fun p : PlanarVagueMeasure ↦ p.restrict D
  have hD : MeasurableSet D := isClosed_closure.measurableSet
  have hU := PlanarVagueMeasure.measurable_restrict hD
  have hV : Measurable V := continuous_subtype_val.comp ((continuous_apply f).comp
    PlanarVagueMeasure.continuous_laplace) |>.measurable
  have hVU (p : PlanarVagueMeasure) : V (U p)=V p :=
    congrArg (fun x : ℝ ↦ Real.exp (-x)) (planar_testIntegral_restrict_of_support f.val p hD
      (subset_tsupport _))
  have hInt (ρ : Measure PlanarVagueMeasure) : (∫ p,V p ∂ρ.map U)=∫ p,V p ∂ρ := by
    rw [integral_map hU.aemeasurable hV.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall hVU)
  have h := tendsto_integral_of_tvDist_tendsto_zero (fun n ↦ (P n:Measure PlanarVagueMeasure).map U)
    ((ν:Measure PlanarVagueMeasure).map U) (hB hD f.val.hasCompactSupport.isBounded)
    hV (M:=1) (fun p ↦ (abs_of_nonneg (PlanarVagueMeasure.laplace p f).property.1).trans_le
      (PlanarVagueMeasure.laplace p f).property.2)
  simpa only [hInt] using h

end NHBandPoisson
