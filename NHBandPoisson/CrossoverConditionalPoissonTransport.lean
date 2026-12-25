module

public import NHBandPoisson.CrossoverCountTransportTriangle
public import NHBandPoisson.CrossoverPoissonCountVectorRateKernel
public import NHBandPoisson.CrossoverCountTruncationTransport
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! Conditional Poisson approximation for finite arrays of count
vectors, with cost measured by the sum of absolute coordinate errors. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]

theorem measurable_integral_crossoverCountKernel_nonneg (κ : Kernel Ω (I → ℕ))
    (f : (I → ℕ) → ℝ) (h : ∀ v,0≤f v) : Measurable (fun x ↦ ∫ v,f v ∂κ x) := by
  have hf : Measurable f := Measurable.of_discrete
  simp_rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h) hf.aestronglyMeasurable]
  exact ((Measure.measurable_lintegral hf.ennreal_ofReal).comp κ.measurable).ennreal_toReal

/-- Conditional singleton Poisson approximation with measured errors
from multiple hits, squared arc means, and the total intensity mismatch. -/
theorem exists_crossoverConditionalPoissonTransport
    (σ : Measure Ω) [IsProbabilityMeasure σ] (μ : J → Kernel Ω (I → ℕ))
    [∀ j,IsMarkovKernel (μ j)] (ν : I → ℝ≥0)
    (hI : ∀ᵐ x ∂σ,∀ j i,Integrable (fun k : I → ℕ ↦ (k i:ℝ)) (μ j x)) :
    let m x j i := countVectorCoordinateMean (μ j x) i
    let e x := ∑ j,expectedCountVectorMultipleHit (μ j x)
    let s x := ∑ j,(∑ i,m x j i)^2
    let r x := ∑ i,|(∑ j,m x j i)-(ν i:ℝ)|
    ∃ Γ : Measure ((I → ℕ) × (I → ℕ)),
      Γ.map Prod.fst=σ.bind (fun x ↦ (Measure.pi (fun j ↦ μ j x)).map sumCountVectors) ∧
      Γ.map Prod.snd=poissonCountVectorLaw ν ∧
      (∫⁻ p,crossoverCountTransportCost p ∂Γ)≤
        (∫⁻ x,ENNReal.ofReal (s x) ∂σ)+2*(∫⁻ x,ENNReal.ofReal (e x) ∂σ)+(∫⁻ x,ENNReal.ofReal (r x) ∂σ) := by
  intro m e s r
  let V := I → ℕ
  let p (x : Ω) (j : J) (i : I) := (μ j x).real {unitCountVector i}
  let q (x : Ω) (i : I) := ∑ j,(μ j x {unitCountVector i}).toNNReal
  have hq (i : I) : Measurable (fun x ↦ q x i) :=
    Finset.measurable_fun_sum _ fun j _ ↦ ((μ j).measurable_coe (measurableSet_singleton _)).ennreal_toNNReal
  let A := crossoverSumCountCoupling (fun j ↦ crossoverCountTruncationKernel (μ j))
  let B := crossoverSumCountCoupling (fun j ↦ crossoverSingletonPoissonKernel (μ j))
  let C := crossoverPoissonCountVectorRateKernel (fun i x ↦ q x i) (fun i _ ↦ ν i) hq
    (fun _ ↦ measurable_const)
  let LA := A ∘ₘ σ
  let LB := B ∘ₘ σ
  let LC := C ∘ₘ σ
  let R := σ.bind (fun x ↦ (Measure.pi (fun j ↦ μ j x)).map sumCountVectors)
  let S := σ.bind (fun x ↦ (Measure.pi (fun j ↦ (μ j x).map truncateCountVector)).map sumCountVectors)
  let Q := σ.bind (fun x ↦ poissonCountVectorLaw (q x))
  have hA (x : Ω) := crossoverSumCountCoupling_spec (fun j ↦ crossoverCountTruncationKernel (μ j)) x
  have hB (x : Ω) := crossoverSumCountCoupling_spec (fun j ↦ crossoverSingletonPoissonKernel (μ j)) x
  have hB' (x : Ω) (j : J) := crossoverSingletonPoissonKernel_spec (μ j) x
  have hC (x : Ω) := crossoverPoissonCountVectorRateKernel_spec
    (fun i x ↦ q x i) (fun i _ ↦ ν i) hq (fun _ ↦ measurable_const) x
  have hA₁ : LA.map Prod.fst=R := by
    change (σ.bind A).map Prod.fst=R
    rw [Measure.map_bind A.measurable.aemeasurable measurable_fst.aemeasurable]
    apply Measure.bind_congr_right
    filter_upwards [hI] with x hx
    rw [(hA x).1]
    exact congrArg (Measure.map sumCountVectors)
      (congrArg Measure.pi (funext fun j ↦ (crossoverCountTruncationKernel_spec (μ j) x (hx j)).1))
  have hA₂ : LA.map Prod.snd=S := by
    change (σ.bind A).map Prod.snd=S
    rw [Measure.map_bind A.measurable.aemeasurable measurable_snd.aemeasurable]
    apply Measure.bind_congr_right
    filter_upwards [hI] with x hx
    rw [(hA x).2.1]
    exact congrArg (Measure.map sumCountVectors)
      (congrArg Measure.pi (funext fun j ↦ (crossoverCountTruncationKernel_spec (μ j) x (hx j)).2.1))
  have hB₁ : LB.map Prod.fst=S := by
    change (σ.bind B).map Prod.fst=S
    rw [Measure.map_bind B.measurable.aemeasurable measurable_fst.aemeasurable]
    apply Measure.bind_congr_right
    exact ae_of_all _ fun x ↦ (hB x).1.trans
      (congrArg (Measure.map sumCountVectors) (congrArg Measure.pi (funext fun j ↦ (hB' x j).1)))
  have hB₂ : LB.map Prod.snd=Q := by
    change (σ.bind B).map Prod.snd=Q
    rw [Measure.map_bind B.measurable.aemeasurable measurable_snd.aemeasurable]
    apply Measure.bind_congr_right
    exact ae_of_all _ fun x ↦ (hB x).2.1.trans
      ((congrArg (Measure.map sumCountVectors) (congrArg Measure.pi (funext fun j ↦ (hB' x j).2.1))).trans
        (poissonCountVectorLaw_superposition _))
  have hC₁ : LC.map Prod.fst=Q := by
    change (σ.bind C).map Prod.fst=Q
    rw [Measure.map_bind C.measurable.aemeasurable measurable_fst.aemeasurable]
    exact Measure.bind_congr_right (ae_of_all _ fun x ↦ (hC x).1)
  have hC₂ : LC.map Prod.snd=poissonCountVectorLaw ν := by
    change (σ.bind C).map Prod.snd=_
    rw [Measure.map_bind C.measurable.aemeasurable measurable_snd.aemeasurable,
      Measure.bind_congr_right (ae_of_all _ fun x ↦ (hC x).2.1),Measure.bind_const,measure_univ,one_smul]
  have hNonneg (x : Ω) (j : J) : 0≤expectedCountVectorMultipleHit (μ j x) := by
    apply integral_nonneg
    intro k
    change 0≤multipleHitCount (countVectorTotal k:ℝ)
    unfold multipleHitCount
    split_ifs <;> positivity
  have hE (x : Ω) : 0≤e x := Finset.sum_nonneg (fun j _ ↦ hNonneg x j)
  have hR (x : Ω) : 0≤r x := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
  have hEm : Measurable e := Finset.measurable_fun_sum _ fun j _ ↦
    measurable_integral_crossoverCountKernel_nonneg (μ j) _ (fun k ↦ by unfold multipleHitCount; split_ifs <;> positivity)
  have hAm : (∫⁻ v,crossoverCountTransportCost v ∂LA)≤∫⁻ x,ENNReal.ofReal (e x) ∂σ := by
    apply crossoverCountTransportCost_bind
    filter_upwards [hI] with x hx
    refine (hA x).2.2.trans_eq ?_
    simp_rw [(crossoverCountTruncationKernel_spec (μ _) x (hx _)).2.2]
    exact (ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hNonneg x j)).symm
  have hBm : (∫⁻ v,crossoverCountTransportCost v ∂LB)≤∫⁻ x,ENNReal.ofReal (s x) ∂σ := by
    apply crossoverCountTransportCost_bind
    filter_upwards [hI] with x hx
    refine (hB x).2.2.trans ?_
    change (∑ j,∫⁻ v,crossoverCountTransportCost v ∂crossoverSingletonPoissonKernel (μ j) x)≤_
    have hSq (j : J) : 0≤(∑ i,m x j i)^2 := sq_nonneg _
    rw [show ENNReal.ofReal (s x)=∑ j,ENNReal.ofReal ((∑ i,m x j i)^2)
      from ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hSq j)]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    change (∫⁻ v,ENNReal.ofReal (crossoverCountVectorCost v.1 v.2)
      ∂crossoverSingletonPoissonKernel (μ j) x)≤_
    rw [← ofReal_integral_eq_lintegral_ofReal (hB' x j).2.2.1
      (ae_of_all _ fun v ↦ crossoverCountVectorCost_nonneg v.1 v.2)]
    have hp : 0≤(crossoverSingletonProbability (μ j) x:ℝ) := measureReal_nonneg
    have hle : (crossoverSingletonProbability (μ j) x:ℝ)≤∑ i,m x j i := by
      rw [crossoverSingletonProbability_eq_sum]
      exact Finset.sum_le_sum fun i _ ↦ (countVectorMoment_bounds (μ j x) (hx j)).1 i
    exact ENNReal.ofReal_le_ofReal ((hB' x j).2.2.2.trans (pow_le_pow_left₀ hp hle 2))
  have hCm : (∫⁻ v,crossoverCountTransportCost v ∂LC)≤
      (∫⁻ x,ENNReal.ofReal (e x) ∂σ)+(∫⁻ x,ENNReal.ofReal (r x) ∂σ) := by
    have h := crossoverCountTransportCost_bind σ C (b:=fun x ↦ ENNReal.ofReal (e x+r x)) (by
      filter_upwards [hI] with x hx
      refine (hC x).2.2.trans (ENNReal.ofReal_le_ofReal ?_)
      have he (i : I) : (q x i:ℝ)=∑ j,p x j i := by simp only [q,p,NNReal.coe_sum,ENNReal.coe_toNNReal_eq_toReal,measureReal_def]
      have hp (j : J) (i : I) : p x j i≤m x j i := (countVectorMoment_bounds (μ j x) (hx j)).1 i
      have hCell (i : I) : |(q x i:ℝ)-(ν i:ℝ)|≤(∑ j,(m x j i-p x j i))+|(∑ j,m x j i)-(ν i:ℝ)| := by
        rw [he i]
        refine (abs_sub_le _ (∑ j,m x j i) _).trans_eq ?_
        rw [abs_of_nonpos (sub_nonpos.mpr (Finset.sum_le_sum fun j _ ↦ hp j i)),
          neg_sub,Finset.sum_sub_distrib]
      refine (Finset.sum_le_sum fun i _ ↦ hCell i).trans_eq ?_
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ (countVectorMoment_bounds (μ j x) (hx j)).2.1)
    have hEm' : Measurable (fun x ↦ ENNReal.ofReal (e x)) := hEm.ennreal_ofReal
    simpa only [ENNReal.ofReal_add (hE _) (hR _),lintegral_add_left hEm'] using h
  have : IsProbabilityMeasure S := by rw [← hA₂]; exact
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure Q := by rw [← hB₂]; exact
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  obtain ⟨P,hP₁,hP₂,hP⟩ := exists_crossoverCountTransport_glue hA₁ hA₂ hB₁ hB₂
  obtain ⟨Γ,hΓ₁,hΓ₂,hΓ⟩ := exists_crossoverCountTransport_glue hP₁ hP₂ hC₁ hC₂
  refine ⟨Γ,hΓ₁,hΓ₂,(hΓ.trans (add_le_add hP le_rfl)).trans ?_⟩
  exact (add_le_add (add_le_add hAm hBm) hCm).trans_eq (by rw [two_mul]; ac_rfl)

end NHBandPoisson
