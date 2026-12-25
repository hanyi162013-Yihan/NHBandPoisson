module

public import NHBandPoisson.PlanarPoissonDisjointLaplace
public import NHBandPoisson.UnitCubeMoments

/-! The limiting window probabilities are products of Poisson masses
for windows whose overlaps have zero area. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

private noncomputable def compactWindowExpCounts (B : I→Set ℂ) (p : PlanarVagueMeasure) :
    UnitIntervalCube I :=
  fun i ↦ ⟨Real.exp (-p.measure.real (B i)),Real.exp_nonneg _,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)⟩

private theorem measurable_compactWindowExpCounts {B : I→Set ℂ} (hB : ∀ i,IsCompact (B i)) :
    Measurable (compactWindowExpCounts B) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (Real.continuous_exp.measurable.comp
    (PlanarVagueMeasure.measurable_compactWindowMass (hB i)).neg).subtype_mk

private noncomputable def natWindowExpCounts (k : I→ℕ) : UnitIntervalCube I :=
  fun i ↦ ⟨Real.exp (-(k i:ℝ)),Real.exp_nonneg _,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))⟩

private theorem measurable_natWindowExpCounts : Measurable (natWindowExpCounts (I:=I)) := by
  apply measurable_pi_iff.mpr
  intro i
  have h : Measurable (fun n : ℕ ↦
      (⟨Real.exp (-(n:ℝ)),Real.exp_nonneg _,Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (Nat.cast_nonneg _))⟩ : Set.Icc (0:ℝ) 1)) := measurable_of_countable _
  exact h.comp (measurable_pi_apply i)

private theorem natWindowExpCounts_injective : Function.Injective (natWindowExpCounts (I:=I)) := by
  intro a b h
  funext i
  have he : Real.exp (-(a i:ℝ))=Real.exp (-(b i:ℝ)) := congrArg Subtype.val (congrFun h i)
  exact_mod_cast neg_inj.mp (Real.exp_injective he)

private theorem monomial_natWindowExpCounts (a k : I→ℕ) :
    (∏ i,((natWindowExpCounts k i:ℝ))^(a i))=Real.exp (-(∑ i,(a i:ℝ)*(k i:ℝ))) := by
  change (∏ i,Real.exp (-(k i:ℝ))^(a i))=_
  simp_rw [← Real.exp_nat_mul,mul_neg]
  rw [← Real.exp_sum,Finset.sum_neg_distrib]

/-- Integer count laws are determined by their Laplace transforms at
all vectors of nonnegative integer arguments. -/
theorem measure_eq_of_countVectorLaplace (μ ν : Measure (I→ℕ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ a : I→ℕ,
      (∫ k : I→ℕ,Real.exp (-(∑ i,(a i:ℝ)*(k i:ℝ))) ∂μ)=
        ∫ k : I→ℕ,Real.exp (-(∑ i,(a i:ℝ)*(k i:ℝ))) ∂ν) : μ=ν := by
  let Y := natWindowExpCounts (I:=I)
  have hY : Measurable Y := measurable_natWindowExpCounts
  have hMap : μ.map Y=ν.map Y := by
    let : IsProbabilityMeasure (μ.map Y) :=
      (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
    let : IsProbabilityMeasure (ν.map Y) :=
      (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
    apply measure_eq_of_unitCube_monomial_integrals
    intro a
    let F (x : UnitIntervalCube I) := ∏ i,(x i:ℝ)^(a i)
    have hF : Continuous F := continuous_finsetProd _ fun i _ ↦
      (continuous_subtype_val.comp (continuous_apply i)).pow (a i)
    change (∫ x,F x ∂μ.map Y)=∫ x,F x ∂ν.map Y
    rw [integral_map hY.aemeasurable hF.aestronglyMeasurable,
      integral_map hY.aemeasurable hF.aestronglyMeasurable]
    simpa only [F,Y,monomial_natWindowExpCounts] using h a
  apply Measure.ext_of_singleton
  intro k
  have hSet : MeasurableSet ({Y k}:Set (UnitIntervalCube I)) := measurableSet_singleton _
  have hPre : Y ⁻¹' {Y k}={k} := by
    ext a
    change Y a=Y k ↔ a=k
    exact ⟨fun he ↦ natWindowExpCounts_injective he,congrArg Y⟩
  have he := congrArg (fun m : Measure (UnitIntervalCube I) ↦ m {Y k}) hMap
  change (μ.map Y) {Y k}=(ν.map Y) {Y k} at he
  rwa [Measure.map_apply hY hSet,Measure.map_apply hY hSet,hPre] at he

set_option maxHeartbeats 1600000 in
private theorem compactWindowExpCounts_law_eq {B : I→Set ℂ}
    (hB : ∀ i,IsCompact (B i)) (hDis : ∀ i j,i≠j → volume (B i∩B j)=0) :
    (unitPlanarPoissonLaw:Measure PlanarVagueMeasure).map (compactWindowExpCounts B)=
      (Measure.pi (fun i ↦ poissonMeasure (volume (B i)).toNNReal)).map natWindowExpCounts := by
  let X := compactWindowExpCounts B
  let Y := natWindowExpCounts (I:=I)
  let μ := (unitPlanarPoissonLaw:Measure PlanarVagueMeasure)
  let ρ (i : I) := (volume (B i)).toNNReal
  let ν := Measure.pi (fun i ↦ poissonMeasure (ρ i))
  have hX : Measurable X := measurable_compactWindowExpCounts hB
  have hY : Measurable Y := measurable_natWindowExpCounts
  have hP : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hQ : IsProbabilityMeasure (ν.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  change μ.map X=ν.map Y
  apply measure_eq_of_unitCube_monomial_integrals
  intro a
  let F (x : UnitIntervalCube I) := ∏ i,(x i:ℝ)^(a i)
  have hF : Continuous F := continuous_finsetProd _ fun i _ ↦
    (continuous_subtype_val.comp (continuous_apply i)).pow (a i)
  change (∫ x,F x ∂μ.map X)=∫ x,F x ∂ν.map Y
  rw [integral_map hX.aemeasurable hF.aestronglyMeasurable,
    integral_map hY.aemeasurable hF.aestronglyMeasurable]
  have hLeft (p : PlanarVagueMeasure) : F (X p)=Real.exp (-(∑ i,(a i:ℝ)*p.measure.real (B i))) := by
    change (∏ i,Real.exp (-p.measure.real (B i))^(a i))=_
    simp_rw [← Real.exp_nat_mul,mul_neg]
    rw [← Real.exp_sum,Finset.sum_neg_distrib]
  have hRight (k : I→ℕ) : F (Y k)=∏ i,(Real.exp (-(a i:ℝ)))^(k i) := by
    apply Finset.prod_congr rfl
    intro i _
    change (Real.exp (-(k i:ℝ)))^(a i)=(Real.exp (-(a i:ℝ)))^(k i)
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [hLeft,hRight]
  rw [integral_unitPlanarPoissonLaw_windowLaplace_disjoint hB hDis (fun i ↦ (a i:ℝ))
    (fun i ↦ Nat.cast_nonneg _)]
  unfold ν
  rw [integral_fintype_prod_eq_prod (fun i (k : ℕ) ↦ (Real.exp (-(a i:ℝ)))^k)]
  simp_rw [PlanarPoissonWindow.integral_poisson_pow]
  rfl

private theorem compactWindowExpCounts_preimage_singleton_probability {B : I→Set ℂ}
    (hB : ∀ i,IsCompact (B i)) (k : I→ℕ) :
    ((unitPlanarPoissonLaw:Measure PlanarVagueMeasure).map (compactWindowExpCounts B))
        {natWindowExpCounts k}=
      (unitPlanarPoissonLaw:Measure PlanarVagueMeasure) (planarWindowCountEvent B k) := by
  have hX := measurable_compactWindowExpCounts hB
  have hS : MeasurableSet ({natWindowExpCounts k}:Set (UnitIntervalCube I)) := measurableSet_singleton _
  rw [Measure.map_apply hX hS]
  have hC := PlanarPoissonSample.continuous_configuration.measurable
  change (PlanarPoissonSample.law.map PlanarPoissonSample.configuration)
      (compactWindowExpCounts B ⁻¹' {natWindowExpCounts k})=
    (PlanarPoissonSample.law.map PlanarPoissonSample.configuration) (planarWindowCountEvent B k)
  rw [Measure.map_apply hC (hX hS),Measure.map_apply hC (measurableSet_planarWindowCountEvent hB k)]
  congr 1
  ext x
  have hNat (i : I) : ∃ n : ℕ,(PlanarPoissonSample.configuration x).measure.real (B i)=(n:ℝ) := by
    obtain ⟨n,hn⟩ := PlanarPoissonSample.exists_nat_atoms_apply_of_bounded x (hB i).measurableSet (hB i).isBounded
    refine ⟨n,?_⟩
    change (PlanarPoissonSample.atoms x (B i)).toReal=_
    rw [hn,ENNReal.toReal_natCast]
  choose a ha using hNat
  have hXa : compactWindowExpCounts B (PlanarPoissonSample.configuration x)=natWindowExpCounts a := by
    funext i
    apply Subtype.ext
    change Real.exp (-(PlanarPoissonSample.configuration x).measure.real (B i))=Real.exp (-(a i:ℝ))
    rw [ha]
  change compactWindowExpCounts B (PlanarPoissonSample.configuration x)∈
      ({natWindowExpCounts k}:Set (UnitIntervalCube I)) ↔
    PlanarPoissonSample.configuration x∈planarWindowCountEvent B k
  rw [hXa,mem_singleton_iff,mem_planarWindowCountEvent_iff ha]
  exact ⟨fun h ↦ congrFun (natWindowExpCounts_injective h),
    fun h ↦ congrArg natWindowExpCounts (funext h)⟩

/-- Exact joint probabilities of the unit Poisson counts. Pairwise
intersections may contain boundary points of zero Lebesgue area. -/
theorem unitPlanarPoissonLaw_windowCountEvent_eq_product {B : I→Set ℂ}
    (hB : ∀ i,IsCompact (B i)) (hDis : ∀ i j,i≠j → volume (B i∩B j)=0) (k : I→ℕ) :
    (unitPlanarPoissonLaw:Measure PlanarVagueMeasure) (planarWindowCountEvent B k)=
      ∏ i,poissonMeasure (volume (B i)).toNNReal {k i} := by
  rw [← compactWindowExpCounts_preimage_singleton_probability hB,
    compactWindowExpCounts_law_eq hB hDis,
    Measure.map_apply measurable_natWindowExpCounts (measurableSet_singleton _)]
  have he : natWindowExpCounts ⁻¹' {natWindowExpCounts k}=univ.pi (fun i ↦ {k i}) := by
    ext a
    change natWindowExpCounts a∈({natWindowExpCounts k}:Set (UnitIntervalCube I)) ↔
      a∈univ.pi (fun i ↦ {k i})
    simp only [mem_singleton_iff,Set.mem_pi,mem_univ,true_implies]
    exact ⟨fun h ↦ congrFun (natWindowExpCounts_injective h),
      fun h ↦ congrArg natWindowExpCounts (funext h)⟩
  rw [he,Measure.pi_pi]

theorem tendsto_scaledBandWindowCountProbabilities_independent
    {W L : ℕ→ℕ} (μ : ∀ n : ℕ,Measure (BandMatrix (W n) (L n)))
    [∀ n,IsProbabilityMeasure (μ n)] (s : ℕ→ℝ) (z : ℕ→ℂ)
    (h : Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (μ n) (s n) (z n))
      atTop (𝓝 unitPlanarPoissonLaw))
    {B : I→Set ℂ} (hB : ∀ i,IsCompact (B i)) (hNull : ∀ i,volume (frontier (B i))=0)
    (hDis : ∀ i j,i≠j → volume (B i∩B j)=0) (k : I→ℕ) :
    Tendsto (fun n ↦ μ n {A | ∀ i,scaledBandWindowCount (s n) (z n) (B i) A=k i})
      atTop (𝓝 (∏ i,poissonMeasure (volume (B i)).toNNReal {k i})) := by
  rw [← unitPlanarPoissonLaw_windowCountEvent_eq_product hB hDis]
  exact tendsto_scaledBandWindowCountProbabilities μ s z h hB hNull k

end NHBandPoisson
