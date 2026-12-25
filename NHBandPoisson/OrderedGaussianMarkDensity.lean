module

public import NHBandPoisson.NondegenerateGaussianDensity
public import NHBandPoisson.OrderedRankGaussianMarkedLaw

/-! Finite rank observations have the same null events as the product
of the observed geometry and Lebesgue measure on the mark vectors. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I G X : Type*} [Fintype I] [DecidableEq I]
variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

set_option maxHeartbeats 1800000 in
theorem finiteRankGaussianMarkedLaw_equivalent_prod_volume [Fintype G]
    (Q : ProbabilityMeasure (X × (G → GaussianCovarianceCone I)))
    (hK : ∀ᵐ a ∂(Q : Measure (X × (G → GaussianCovarianceCone I))), ∀ q, (a.2 q).val.PosDef) :
    let μ := (finiteRankGaussianMarkedLaw Q : Measure (X × (G → EuclideanSpace ℝ I)))
    let ν := ((Q.map Prod.fst : ProbabilityMeasure X) : Measure X).prod volume
    μ ≪ ν ∧ ν ≪ μ := by
  let V := EuclideanSpace ℝ I
  let Z := X × (G → GaussianCovarianceCone I)
  let μ : Measure Z := Q
  let ν := Measure.pi (fun _ : G ↦ stdGaussian V)
  let vol : Measure (G → V) := volume
  let R := rankGaussianReadout (X := X) (G := G) (I := I)
  have hR : Measurable R := continuous_rankGaussianReadout.measurable
  have hZero (D : Set (X × (G → V))) (hD : MeasurableSet D) :
      ((μ.prod ν).map R) D = 0 ↔ (μ.map Prod.fst).prod vol D = 0 := by
    rw [Measure.map_apply hR hD, Measure.measure_prod_null (hR hD), Measure.measure_prod_null hD]
    have hMeas : MeasurableSet {x : X | vol (Prod.mk x ⁻¹' D) = 0} :=
      (measurable_measure_prodMk_left hD) (measurableSet_singleton 0)
    change (∀ᵐ a ∂μ, ν (Prod.mk a ⁻¹' (R ⁻¹' D)) = 0) ↔
      ∀ᵐ x ∂μ.map Prod.fst, vol (Prod.mk x ⁻¹' D) = 0
    have hMap : (∀ᵐ x ∂μ.map Prod.fst, vol (Prod.mk x ⁻¹' D) = 0) ↔
        ∀ᵐ a ∂μ, vol (Prod.mk a.1 ⁻¹' D) = 0 :=
      ae_map_iff measurable_fst.aemeasurable hMeas
    rw [hMap]
    apply eventually_congr
    filter_upwards [hK] with a ha
    let S (z : G → V) q := sampleGaussianAtCovariance (a.2 q, z q)
    let ξ q := multivariateGaussian (0 : V) (a.2 q).val
    have hq q : Measurable (fun z : V ↦ sampleGaussianAtCovariance (a.2 q, z)) :=
      continuous_sampleGaussianAtCovariance.measurable.comp (measurable_const.prodMk measurable_id)
    have hS : Measurable S := Measurable.of_eval fun q ↦ (hq q).comp (measurable_pi_apply q)
    have hD' : MeasurableSet (Prod.mk a.1 ⁻¹' D) := measurable_prodMk_left hD
    have hEq : ν.map S = Measure.pi ξ := by
      let : ∀ q, IsProbabilityMeasure ((stdGaussian V).map (fun z ↦ sampleGaussianAtCovariance (a.2 q, z))) :=
        fun q ↦ (Measure.isProbabilityMeasure_map_iff (hq q).aemeasurable).mpr inferInstance
      rw [Measure.pi_map_pi (fun q ↦ (hq q).aemeasurable)]
      exact congrArg Measure.pi (funext fun q ↦ map_stdGaussian_sampleGaussianAtCovariance (a.2 q))
    have hF q := multivariateGaussian_zero_equivalent_volume_of_posDef (ha q)
    have hForward : Measure.pi ξ ≪ vol := absolutelyContinuous_pi_fintype _ _ (fun q ↦ (hF q).1)
    have hReverse : vol ≪ Measure.pi ξ := absolutelyContinuous_pi_fintype _ _ (fun q ↦ (hF q).2)
    change ν (S ⁻¹' (Prod.mk a.1 ⁻¹' D)) = 0 ↔ vol (Prod.mk a.1 ⁻¹' D) = 0
    rw [← Measure.map_apply hS hD', hEq]
    exact ⟨fun h ↦ hReverse h, fun h ↦ hForward h⟩
  exact ⟨Measure.AbsolutelyContinuous.mk fun D hD ↦ (hZero D hD).mpr,
    Measure.AbsolutelyContinuous.mk fun D hD ↦ (hZero D hD).mp⟩

set_option maxHeartbeats 1600000 in
theorem orderedRankGaussianMarkedLaw_prefix_equivalent_prod_volume
    (Q : ProbabilityMeasure (X × (ℕ → GaussianCovarianceCone I))) (r : ℕ)
    (hK : ∀ᵐ a ∂(Q : Measure (X × (ℕ → GaussianCovarianceCone I))), ∀ q, (a.2 q).val.PosDef) :
    let μ := ((orderedRankGaussianMarkedLaw Q).map (readOrderedPrefix r) :
      Measure (X × (Fin r → EuclideanSpace ℝ I)))
    let ν := ((Q.map Prod.fst : ProbabilityMeasure X) : Measure X).prod volume
    μ ≪ ν ∧ ν ≪ μ := by
  let P := Q.map (readOrderedPrefix r)
  have hP : P.map Prod.fst = Q.map Prod.fst := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map measurable_fst (continuous_readOrderedPrefix r).measurable
  have hSupp : ∀ᵐ a ∂(P : Measure (X × (Fin r → GaussianCovarianceCone I))), ∀ q, (a.2 q).val.PosDef := by
    have hC : MeasurableSet {a : X × (Fin r → GaussianCovarianceCone I) | ∀ q, (a.2 q).val.PosDef} := by
      have hEach (q : Fin r) : MeasurableSet {a : X × (Fin r → GaussianCovarianceCone I) | (a.2 q).val.PosDef} := by
        have hc : Continuous (fun a : X × (Fin r → GaussianCovarianceCone I) ↦ (a.2 q).val.det) :=
          (continuous_subtype_val.comp ((continuous_apply q).comp continuous_snd)).matrix_det
        convert (hc.measurable (measurableSet_singleton (0 : ℝ))).compl using 1
        ext a
        exact (a.2 q).property.posDef_iff_det_ne_zero
      convert MeasurableSet.iInter hEach using 1
      ext a
      simp
    refine (ae_map_iff (continuous_readOrderedPrefix r).measurable.aemeasurable hC).mpr ?_
    exact hK.mono fun _ h q ↦ h q.val
  rw [map_orderedRankGaussianMarkedLaw_prefix]
  simpa only [hP] using finiteRankGaussianMarkedLaw_equivalent_prod_volume P hSupp

theorem ae_orderedRankGaussianMarkedLaw_rank_notMem_of_volume_eq_zero
    (Q : ProbabilityMeasure (X × (ℕ → GaussianCovarianceCone I))) (q : ℕ)
    (hK : ∀ᵐ a ∂(Q : Measure (X × (ℕ → GaussianCovarianceCone I))), (a.2 q).val.PosDef)
    {D : Set (EuclideanSpace ℝ I)} (hD : MeasurableSet D) (hZero : volume D = 0) :
    ∀ᵐ x ∂(orderedRankGaussianMarkedLaw Q : Measure (X × (ℕ → EuclideanSpace ℝ I))), x.2 q ∉ D := by
  let V := EuclideanSpace ℝ I
  let Z := X × (ℕ → GaussianCovarianceCone I)
  let μ : Measure Z := Q
  let ν := Measure.infinitePi (fun _ : ℕ ↦ stdGaussian V)
  let R := rankGaussianReadout (X := X) (G := ℕ) (I := I)
  have hR : Measurable R := continuous_rankGaussianReadout.measurable
  have hf : Measurable (fun x : X × (ℕ → V) ↦ x.2 q) := (measurable_pi_apply q).comp measurable_snd
  have hE : MeasurableSet {x : X × (ℕ → V) | x.2 q ∉ D} := hf hD.compl
  change ∀ᵐ x ∂(μ.prod ν).map R, x.2 q ∉ D
  apply (ae_map_iff hR.aemeasurable hE).mpr
  apply (Measure.ae_prod_iff_ae_ae (hR hE)).mpr
  filter_upwards [hK] with a ha
  let S (z : V) := sampleGaussianAtCovariance (a.2 q, z)
  let G := multivariateGaussian (0 : V) (a.2 q).val
  have hS : MeasurePreserving S (stdGaussian V) G :=
    ⟨continuous_sampleGaussianAtCovariance.measurable.comp (measurable_const.prodMk measurable_id),
      map_stdGaussian_sampleGaussianAtCovariance (a.2 q)⟩
  have hEval := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ stdGaussian V) q
  have hNull := (multivariateGaussian_zero_equivalent_volume_of_posDef ha).1 hZero
  exact (hS.comp hEval).quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.mp hNull)

end NHBandPoisson
