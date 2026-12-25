module

public import NHBandPoisson.RingOpenSelectedEigenlineProjectorRows
public import NHBandPoisson.SharedBlockProjectionRowsLimit

/-! Finite blocks of a normalized eigenline projector have a Gaussian
outer-product limit under joint weak convergence of the observed covariance. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory TopologicalSpace
open scoped Topology Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable {n L : ℕ}

local notation "A" => BandMatrix (n + 2) L
local notation "H" => BlockUnitaryFamily (n + 2) L
local notation "Index" => Fin (Fintype.card (Site (n + 2) L))

set_option maxHeartbeats 7000000 in
theorem observationLaw_selectedRingOpenEigenlineProjectorRows_eq_haar
    {X : Type*} [MeasurableSpace X] (hL : 4 ≤ L)
    (ordinaryOpen left : I → Bool) {s : I → A → Index} (hs : ∀ j, Measurable (s j))
    (hsInv : ∀ j U x, s j (unitaryBlockConjugation U x) = s j x)
    {b : I → A → Fin L} (hb : ∀ j, Measurable (b j))
    (hbInv : ∀ j U x, b j (unitaryBlockConjugation U x) = b j x)
    {g : A → X} (hg : Measurable g) (hgInv : ∀ U x, g (unitaryBlockConjugation U x) = g x)
    (e : Fin L → R ↪ Fin (n + 2)) :
    observationLaw (matrixLaw (n + 2) L) (hg.prodMk (measurable_selectedRingOpenEigenlineProjectorRows ordinaryOpen left hs hb e)) =
      observationLaw ((matrixLaw (n + 2) L).prod (blockUnitaryHaar (n + 2) L))
        ((hg.comp measurable_fst).prodMk (continuous_complexProjectionRowProjectors.measurable.comp
          (measurable_scaledHaarSharedBlockProjectionRows (measurable_pi_iff.mpr hb)
            (measurable_conjugateBlockDirections (measurable_ringOpenSelectedNormalizedDirections ordinaryOpen left hs hb)) e))) := by
  let μ := matrixLaw (n + 2) L
  let ν := blockUnitaryHaar (n + 2) L
  let ρ (p : A × H) := unitaryBlockConjugation p.2 p.1
  let a := conjugateBlockDirections (ringOpenSelectedNormalizedDirections ordinaryOpen left s b)
  let T := selectedRingOpenEigenlineProjectorRows ordinaryOpen left s b e
  let S (p : A × H) := complexProjectionRowProjectors
    (scaledHaarSharedBlockProjectionRows (fun j ↦ b j p.1) (a p.1) e p.2)
  have hρ : Measurable ρ := measurable_unitaryBlockConjugation_joint
  have hρMap : (μ.prod ν).map ρ = μ := map_prod_stateEndomorphism_of_invariant μ ν ρ hρ
    (fun U ↦ (measurePreserving_unitaryBlockConjugation U).map_eq)
  have ha : Measurable a := measurable_conjugateBlockDirections
    (measurable_ringOpenSelectedNormalizedDirections ordinaryOpen left hs hb)
  have hT : Measurable T := measurable_selectedRingOpenEigenlineProjectorRows ordinaryOpen left hs hb e
  have hS : Measurable S := continuous_complexProjectionRowProjectors.measurable.comp
    (measurable_scaledHaarSharedBlockProjectionRows (measurable_pi_iff.mpr hb) ha e)
  have hRead : ∀ᵐ p ∂μ.prod ν, T (ρ p) = S p := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hT.comp hρ) hS)).2
    filter_upwards [ae_matrixLaw_hasPositiveOrientedBlockRepresentatives_cutPairView
      (by omega : 0 < n + 2) hL] with x hx
    exact ae_of_all _ fun U ↦ selectedRingOpenEigenlineProjectorRows_unitaryBlockConjugation
      ordinaryOpen left s hsInv b hbInv e hx U
  let F (x : A) := (g x, T x)
  let G (p : A × H) := (g p.1, S p)
  let G₀ (p : A × H) := (g p.1, T (ρ p))
  have hF : Measurable F := hg.prodMk hT
  have hComp : F ∘ ρ = G₀ := funext fun p ↦ Prod.ext (hgInv p.2 p.1) rfl
  have hEq : G₀ =ᵐ[μ.prod ν] G := hRead.mono fun _ h ↦ Prod.ext rfl h
  apply ProbabilityMeasure.toMeasure_injective
  change μ.map F = (μ.prod ν).map G
  calc
    _ = ((μ.prod ν).map ρ).map F := by rw [hρMap]
    _ = (μ.prod ν).map G₀ := by rw [Measure.map_map hF hρ, hComp]
    _ = _ := Measure.map_congr hEq

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

def gaussianProjectionRowProjectorGeometryLaw
    (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2))) :
    ProbabilityMeasure (X × (R × R → I → ℂ)) :=
  (gaussianComplexProjectionRowsWithGeometryLaw (R := R) Q).map
    (fun p ↦ (p.1, complexProjectionRowProjectors p.2))

set_option maxHeartbeats 8300000 in
theorem tendsto_selectedRingOpenEigenlineProjectorRows_with_geometry [PseudoMetrizableSpace X]
    (W L : ℕ → ℕ) (hW : Tendsto W atTop atTop) (hL : ∀ n, 4 ≤ L n)
    (ordinaryOpen left : I → Bool)
    {s : ∀ n, I → BandMatrix (W n + 2) (L n) → Fin (Fintype.card (Site (W n + 2) (L n)))}
    (hs : ∀ n j, Measurable (s n j)) (hsInv : ∀ n j U x, s n j (unitaryBlockConjugation U x) = s n j x)
    {b : ∀ n, I → BandMatrix (W n + 2) (L n) → Fin (L n)} (hb : ∀ n j, Measurable (b n j))
    (hbInv : ∀ n j U x, b n j (unitaryBlockConjugation U x) = b n j x)
    {g : ∀ n, BandMatrix (W n + 2) (L n) → X} (hg : ∀ n, Measurable (g n))
    (hgInv : ∀ n U x, g n (unitaryBlockConjugation U x) = g n x)
    (e : ∀ n, Fin (L n) → R ↪ Fin (W n + 2))
    {Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2))}
    (hCov : Tendsto (fun n ↦ observationLaw (matrixLaw (W n + 2) (L n)) ((hg n).prodMk
      ((continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp
        (measurable_directionsSupportedOnSelectedBlocks (measurable_pi_iff.mpr (hb n))
          (measurable_conjugateBlockDirections
            (measurable_ringOpenSelectedNormalizedDirections ordinaryOpen left (hs n) (hb n))))))) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw (matrixLaw (W n + 2) (L n)) ((hg n).prodMk
      (measurable_selectedRingOpenEigenlineProjectorRows ordinaryOpen left (hs n) (hb n) (e n))))
      atTop (𝓝 (gaussianProjectionRowProjectorGeometryLaw (R := R) Q)) := by
  let a n := conjugateBlockDirections (ringOpenSelectedNormalizedDirections ordinaryOpen left (s n) (b n))
  let B n (x : BandMatrix (W n + 2) (L n)) j := b n j x
  have ha n : Measurable (a n) := measurable_conjugateBlockDirections
    (measurable_ringOpenSelectedNormalizedDirections ordinaryOpen left (hs n) (hb n))
  have hB n : Measurable (B n) := measurable_pi_iff.mpr (hb n)
  have h := tendsto_scaledHaarSharedBlockProjectionRows_with_geometry W L hW e
    (fun n ↦ matrixLaw (W n + 2) (L n)) hg hB ha hCov
  let T (p : X × Matrix R I ℂ) := (p.1, complexProjectionRowProjectors p.2)
  have hT : Continuous T := continuous_fst.prodMk (continuous_complexProjectionRowProjectors.comp continuous_snd)
  have hMap := (ProbabilityMeasure.continuous_map hT).continuousAt.tendsto.comp h
  refine hMap.congr fun n ↦ ?_
  rw [observationLaw_selectedRingOpenEigenlineProjectorRows_eq_haar (hL n) ordinaryOpen left
    (hs n) (hsInv n) (hb n) (hbInv n) (hg n) (hgInv n) (e n)]
  exact ProbabilityMeasure.toMeasure_injective (Measure.map_map hT.measurable
    (((hg n).comp measurable_fst).prodMk (measurable_scaledHaarSharedBlockProjectionRows (hB n) (ha n) (e n))))

end NHBandPoisson
