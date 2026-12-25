module

public import NHBandPoisson.NondegenerateGaussianSupport
public import NHBandPoisson.OrderedRankGaussianMarkedLaw

/-! Conditional on a positive definite covariance array, any nonempty
open event of the ordered marks has positive probability. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

theorem isOpenPosMeasure_infinitePi_of_coordinates {J : Type*} {V : J → Type*}
    [∀ j, TopologicalSpace (V j)] [∀ j, MeasurableSpace (V j)] [∀ j, OpensMeasurableSpace (V j)]
    (μ : ∀ j, Measure (V j)) [∀ j, IsProbabilityMeasure (μ j)] [∀ j, (μ j).IsOpenPosMeasure] :
    (Measure.infinitePi μ).IsOpenPosMeasure := by
  classical
  refine ⟨fun U hU ⟨x, hx⟩ ↦ ne_of_gt ?_⟩
  have hu := hU.mem_nhds hx
  rw [nhds_pi, Filter.mem_pi'] at hu
  obtain ⟨J₀, S, hS, hSU⟩ := hu
  let T j := interior (S j)
  have hTU : Set.pi (J₀ : Set J) T ⊆ U :=
    (Set.pi_mono fun _ _ ↦ interior_subset).trans hSU
  apply lt_of_lt_of_le _ (measure_mono hTU)
  rw [Measure.infinitePi_pi μ (fun j _ ↦ isOpen_interior.measurableSet)]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ isOpen_interior.measure_ne_zero (μ j)
    ⟨x j, mem_interior_iff_mem_nhds.mpr (hS j)⟩)

variable {I X : Type*} [Fintype I] [DecidableEq I]
variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

theorem orderedRankGaussianMarkedLaw_prod_pos
    (Q : ProbabilityMeasure (X × (ℕ → GaussianCovarianceCone I)))
    (hK : ∀ᵐ a ∂(Q : Measure (X × (ℕ → GaussianCovarianceCone I))), ∀ q, (a.2 q).val.PosDef)
    {A : Set X} (hA : MeasurableSet A) (hApos : 0 < ((Q.map Prod.fst : ProbabilityMeasure X) : Measure X) A)
    {U : Set (ℕ → EuclideanSpace ℝ I)} (hU : IsOpen U) (hUne : U.Nonempty) :
    0 < (orderedRankGaussianMarkedLaw Q : Measure (X × (ℕ → EuclideanSpace ℝ I))) (A ×ˢ U) := by
  let V := EuclideanSpace ℝ I
  let Z := X × (ℕ → GaussianCovarianceCone I)
  let μ : Measure Z := Q
  let ν := Measure.infinitePi (fun _ : ℕ ↦ stdGaussian V)
  have hR : Measurable (rankGaussianReadout (X := X) (G := ℕ) (I := I)) :=
    continuous_rankGaussianReadout.measurable
  change 0 < ((μ.prod ν).map rankGaussianReadout) (A ×ˢ U)
  rw [Measure.map_apply hR (hA.prod hU.measurableSet)]
  apply pos_iff_ne_zero.mpr
  intro hn
  have hNull := (Measure.measure_prod_null (μ := μ) (ν := ν) (hR (hA.prod hU.measurableSet))).mp hn
  have hNullA : ∀ᵐ a ∂μ, a.1 ∉ A := by
    filter_upwards [hK, hNull] with a ha hz
    intro hAx
    let S (z : ℕ → V) q := sampleGaussianAtCovariance (a.2 q, z q)
    have hS : Measurable S := Measurable.of_eval fun q ↦ continuous_sampleGaussianAtCovariance.measurable.comp
      (measurable_const.prodMk (measurable_pi_apply q))
    have hz' : ν (S ⁻¹' U) = 0 := by
      convert hz using 2
      ext z
      simp [S, rankGaussianReadout, hAx]
    have hMap := map_infiniteStandardGaussian_rankReadout a.2
    let ξ q := multivariateGaussian (0 : V) (a.2 q).val
    let : ∀ q, (ξ q).IsOpenPosMeasure := fun q ↦ isOpenPosMeasure_multivariateGaussian_zero_of_posDef (ha q)
    let : (Measure.infinitePi ξ).IsOpenPosMeasure := isOpenPosMeasure_infinitePi_of_coordinates ξ
    apply hU.measure_ne_zero (Measure.infinitePi ξ) hUne
    rw [← show ν.map S = Measure.infinitePi ξ from hMap, Measure.map_apply hS hU.measurableSet, hz']
  have hZero : μ (Prod.fst ⁻¹' A) = 0 := measure_eq_zero_iff_ae_notMem.mpr hNullA
  apply hApos.ne'
  change μ.map Prod.fst A = 0
  rwa [Measure.map_apply measurable_fst hA]

end NHBandPoisson
