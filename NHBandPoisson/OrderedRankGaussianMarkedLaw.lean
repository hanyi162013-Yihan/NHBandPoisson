module

public import NHBandPoisson.GaussianProductCovariance
public import NHBandPoisson.MatchingFibreObservationLaw
public import NHBandPoisson.PeriodicOrderedAnchorDirectionLaw

/-! Independent standard Gaussian vectors mark each rank after applying
the covariance assigned to that rank by the observed profile. -/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I G X : Type*} [Fintype I] [DecidableEq I]

def rankGaussianReadout (a : (X × (G → GaussianCovarianceCone I)) × (G → EuclideanSpace ℝ I)) :
    X × (G → EuclideanSpace ℝ I) :=
  (a.1.1, fun i ↦ sampleGaussianAtCovariance (a.1.2 i, a.2 i))

theorem continuous_rankGaussianReadout [TopologicalSpace X] :
    Continuous (rankGaussianReadout (X := X) (G := G) (I := I)) :=
  (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun i ↦
    continuous_sampleGaussianAtCovariance.comp
      (((continuous_apply i).comp (continuous_snd.comp continuous_fst)).prodMk
        ((continuous_apply i).comp continuous_snd)))

variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

def orderedRankGaussianMarkedLaw (Q : ProbabilityMeasure (X × (ℕ → GaussianCovarianceCone I))) :
    ProbabilityMeasure (X × (ℕ → EuclideanSpace ℝ I)) :=
  observationLaw ((Q : Measure _).prod (Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ I)))
    continuous_rankGaussianReadout.measurable

def finiteRankGaussianMarkedLaw [Fintype G] (Q : ProbabilityMeasure (X × (G → GaussianCovarianceCone I))) :
    ProbabilityMeasure (X × (G → EuclideanSpace ℝ I)) :=
  observationLaw ((Q : Measure _).prod (Measure.pi fun _ : G ↦ stdGaussian (EuclideanSpace ℝ I)))
    continuous_rankGaussianReadout.measurable

theorem map_orderedRankGaussianMarkedLaw_prefix
    (Q : ProbabilityMeasure (X × (ℕ → GaussianCovarianceCone I))) (m : ℕ) :
    (orderedRankGaussianMarkedLaw Q).map (readOrderedPrefix m) =
      finiteRankGaussianMarkedLaw (Q.map (readOrderedPrefix m)) := by
  let V := EuclideanSpace ℝ I
  let K := GaussianCovarianceCone I
  let μ := (Q : Measure (X × (ℕ → K)))
  let ν := Measure.infinitePi (fun _ : ℕ ↦ stdGaussian V)
  let P := readOrderedPrefix (X := X) (Y := K) m
  let R (v : ℕ → V) (j : Fin m) := v j.val
  have hP : Measurable P := (continuous_readOrderedPrefix m).measurable
  have hR : Measurable R := Measurable.of_eval fun j ↦ measurable_pi_apply j.val
  have hRMap : ν.map R = Measure.pi (fun _ : Fin m ↦ stdGaussian V) := by
    change (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian V)).map (fun x (j : Fin m) ↦ x j.val) = _
    rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
  apply ProbabilityMeasure.toMeasure_injective
  change ((μ.prod ν).map rankGaussianReadout).map (readOrderedPrefix m) =
    ((μ.map P).prod (Measure.pi (fun _ : Fin m ↦ stdGaussian V))).map rankGaussianReadout
  rw [Measure.map_map (continuous_readOrderedPrefix m).measurable continuous_rankGaussianReadout.measurable]
  rw [show readOrderedPrefix (Y := V) m ∘ rankGaussianReadout =
      rankGaussianReadout ∘ Prod.map P R from rfl,
    ← Measure.map_map continuous_rankGaussianReadout.measurable (hP.prodMap hR),
    ← Measure.map_prod_map μ ν hP hR, hRMap]

theorem map_orderedRankGaussianMarkedLaw_fst
    (Q : ProbabilityMeasure (X × (ℕ → GaussianCovarianceCone I))) :
    (orderedRankGaussianMarkedLaw Q).map Prod.fst = Q.map Prod.fst := by
  let μ := (Q : Measure (X × (ℕ → GaussianCovarianceCone I)))
  let ν := Measure.infinitePi (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ I))
  apply ProbabilityMeasure.toMeasure_injective
  change (((μ.prod ν).map rankGaussianReadout).map Prod.fst) = μ.map Prod.fst
  rw [Measure.map_map measurable_fst continuous_rankGaussianReadout.measurable]
  rw [show Prod.fst ∘ rankGaussianReadout (X := X) (G := ℕ) (I := I) = Prod.fst ∘ Prod.fst from rfl]
  rw [← Measure.map_map measurable_fst measurable_fst,
    (measurePreserving_fst (μ := μ) (ν := ν)).map_eq]

theorem map_infiniteStandardGaussian_rankReadout (K : ℕ → GaussianCovarianceCone I) :
    (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ I))).map
      (fun (z : ℕ → EuclideanSpace ℝ I) q ↦ sampleGaussianAtCovariance (K q, z q)) =
    Measure.infinitePi (fun q ↦ multivariateGaussian (0 : EuclideanSpace ℝ I) (K q).val) := by
  have h (q : ℕ) : Measurable (fun z : EuclideanSpace ℝ I ↦ sampleGaussianAtCovariance (K q, z)) :=
    continuous_sampleGaussianAtCovariance.measurable.comp (measurable_const.prodMk measurable_id)
  rw [Measure.infinitePi_map_pi _ h]
  exact congrArg Measure.infinitePi (funext fun q ↦ map_stdGaussian_sampleGaussianAtCovariance (K q))

variable [Fintype G] [DecidableEq G] [SecondCountableTopology X]

set_option maxHeartbeats 1200000 in
theorem finiteRankGaussianMarkedLaw_eq_blockCovariance
    (Q : ProbabilityMeasure (X × (G → GaussianCovarianceCone I))) :
    finiteRankGaussianMarkedLaw Q =
      (gaussianCovarianceMarkedLaw (Q.map (Prod.map id rankBlockCovariance))).map (Prod.map id splitGaussianRanks) := by
  let V := EuclideanSpace ℝ I
  let U := EuclideanSpace ℝ (G × I)
  let K := GaussianCovarianceCone I
  let μ := (Q : Measure (X × (G → K)))
  let ν := Measure.pi (fun _ : G ↦ stdGaussian V)
  let νBlock := stdGaussian U
  let A : X × (G → K) → X × GaussianCovarianceCone (G × I) := Prod.map id rankBlockCovariance
  let B : X × U → X × (G → V) := Prod.map id splitGaussianRanks
  have hA : Measurable A := measurable_id.prodMap continuous_rankBlockCovariance.measurable
  have hB : Measurable B := measurable_id.prodMap continuous_splitGaussianRanks.measurable
  let F (q : (X × (G → K)) × (G → V)) := rankGaussianReadout q
  let S (q : (X × (G → K)) × U) :=
    splitGaussianRanks (sampleGaussianAtCovariance (rankBlockCovariance q.1.2, q.2))
  have hS : Measurable S := continuous_splitGaussianRanks.measurable.comp
    (continuous_sampleGaussianAtCovariance.measurable.comp
      ((continuous_rankBlockCovariance.measurable.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
  have hMap : (μ.prod ν).map F = (μ.prod νBlock).map (fun q ↦ (q.1.1, S q)) := by
    apply map_prod_of_matching_fibre_laws _ _ _ measurable_fst continuous_rankGaussianReadout.measurable.snd hS
    filter_upwards with a
    change ν.map (fun z g ↦ sampleGaussianAtCovariance (a.2 g, z g)) =
      νBlock.map (splitGaussianRanks ∘ fun z ↦ sampleGaussianAtCovariance (rankBlockCovariance a.2, z))
    have hm (g : G) : Measurable (fun z : V ↦ sampleGaussianAtCovariance (a.2 g, z)) :=
      continuous_sampleGaussianAtCovariance.measurable.comp (measurable_const.prodMk measurable_id)
    have hs : Measurable (fun z : U ↦ sampleGaussianAtCovariance (rankBlockCovariance a.2, z)) :=
      continuous_sampleGaussianAtCovariance.measurable.comp (measurable_const.prodMk measurable_id)
    change (Measure.pi (fun _ : G ↦ stdGaussian V)).map _ = _
    rw [Measure.pi_map_pi (fun g ↦ (hm g).aemeasurable), ← Measure.map_map continuous_splitGaussianRanks.measurable hs]
    change (Measure.pi fun g : G ↦ (stdGaussian V).map
      (fun z : V ↦ sampleGaussianAtCovariance (a.2 g, z))) =
      ((stdGaussian U).map (fun z : U ↦ sampleGaussianAtCovariance (rankBlockCovariance a.2, z))).map splitGaussianRanks
    calc
      _ = Measure.pi (fun g : G ↦ multivariateGaussian (0 : V) (a.2 g).val) :=
        congrArg Measure.pi (funext fun g ↦ map_stdGaussian_sampleGaussianAtCovariance (a.2 g))
      _ = (multivariateGaussian (0 : U) (rankBlockCovariance a.2).val).map splitGaussianRanks :=
        (measurePreserving_splitGaussianRanks a.2).map_eq.symm
      _ = _ := congrArg (fun μ : Measure U ↦ μ.map splitGaussianRanks)
        (map_stdGaussian_sampleGaussianAtCovariance (rankBlockCovariance a.2)).symm
  apply ProbabilityMeasure.toMeasure_injective
  change (μ.prod ν).map F = (((μ.map A).prod νBlock).map gaussianCovarianceReadout).map B
  rw [← Measure.map_id (μ := νBlock), Measure.map_prod_map μ νBlock hA measurable_id,
    Measure.map_map continuous_gaussianCovarianceReadout.measurable (hA.prodMap measurable_id),
    Measure.map_map hB (continuous_gaussianCovarianceReadout.measurable.comp (hA.prodMap measurable_id))]
  exact hMap

end NHBandPoisson
