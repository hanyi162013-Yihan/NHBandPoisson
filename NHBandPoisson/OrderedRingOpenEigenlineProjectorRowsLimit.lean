module

public import NHBandPoisson.OrderedComplexHaarBlockRowsLimit
public import NHBandPoisson.RingOpenEigenlineProjectorRowsLaw

/-! Every normalized within-block projector entry converges jointly
in product topology along a common Gram subsequence. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory TopologicalSpace
open scoped Topology Matrix Matrix.Norms.L2Operator ComplexConjugate

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def padFiniteProjectorRows {Y : Type*} [Zero Y] {m : ℕ} (x : Fin m × Fin m → Y) (p : ℕ × ℕ) : Y :=
  if h₁ : p.1 < m then
    if h₂ : p.2 < m then x (⟨p.1, h₁⟩, ⟨p.2, h₂⟩) else 0
  else 0

theorem continuous_padFiniteProjectorRows {Y : Type*} [Zero Y] [TopologicalSpace Y] (m : ℕ) :
    Continuous (padFiniteProjectorRows (Y := Y) (m := m)) := by
  apply continuous_pi
  intro p
  by_cases h₁ : p.1 < m
  · by_cases h₂ : p.2 < m
    · simpa only [padFiniteProjectorRows, dite_eq_left h₁, dite_eq_left h₂] using
        (continuous_apply ((⟨p.1, h₁⟩, ⟨p.2, h₂⟩) : Fin m × Fin m))
    · simpa only [padFiniteProjectorRows, dite_eq_left h₁, dite_eq_right h₂] using (continuous_const (y := (0 : Y)))
  · simpa only [padFiniteProjectorRows, dite_eq_right h₁] using (continuous_const (y := (0 : Y)))

theorem measurable_padFiniteProjectorRows {Y : Type*} [Zero Y] [MeasurableSpace Y] (m : ℕ) :
    Measurable (padFiniteProjectorRows (Y := Y) (m := m)) := by
  apply measurable_pi_iff.mpr
  intro p
  by_cases h₁ : p.1 < m
  · by_cases h₂ : p.2 < m
    · simpa only [padFiniteProjectorRows, dite_eq_left h₁, dite_eq_left h₂] using
        (measurable_pi_apply ((⟨p.1, h₁⟩, ⟨p.2, h₂⟩) : Fin m × Fin m))
    · simpa only [padFiniteProjectorRows, dite_eq_left h₁, dite_eq_right h₂] using
        (measurable_const : Measurable (fun _ : Fin m × Fin m → Y ↦ (0 : Y)))
  · simpa only [padFiniteProjectorRows, dite_eq_right h₁] using
      (measurable_const : Measurable (fun _ : Fin m × Fin m → Y ↦ (0 : Y)))

theorem padFiniteProjectorRows_complexProjectionRowProjectors {m : ℕ} {I : Type*} (x : Matrix (Fin m) I ℂ) :
    padFiniteProjectorRows (complexProjectionRowProjectors x) = complexProjectionRowProjectors (padFiniteRows x) := by
  funext p i
  by_cases h₁ : p.1 < m <;> by_cases h₂ : p.2 < m <;>
    simp [padFiniteProjectorRows, padFiniteRows, complexProjectionRowProjectors, h₁, h₂]

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {n L : ℕ}

local notation "A" => BandMatrix (n + 2) L
local notation "H" => BlockUnitaryFamily (n + 2) L
local notation "Index" => Fin (Fintype.card (Site (n + 2) L))

def orderedRingOpenSelectedEigenlineProjectorRows (ordinaryOpen left : I → Bool) (s : I → A → Index)
    (b : I → A → Fin L) (x : A) : ℕ × ℕ → I → ℂ :=
  padFiniteProjectorRows (selectedRingOpenEigenlineProjectorRows ordinaryOpen left s b (fun _ ↦ Embedding.refl _) x)

theorem measurable_orderedRingOpenSelectedEigenlineProjectorRows
    (ordinaryOpen left : I → Bool) {s : I → A → Index} (hs : ∀ j, Measurable (s j))
    {b : I → A → Fin L} (hb : ∀ j, Measurable (b j)) :
    Measurable (orderedRingOpenSelectedEigenlineProjectorRows ordinaryOpen left s b) :=
  (measurable_padFiniteProjectorRows (n + 2)).comp
    (measurable_selectedRingOpenEigenlineProjectorRows ordinaryOpen left hs hb (fun _ ↦ Embedding.refl _))

set_option maxHeartbeats 9300000 in
theorem observationLaw_orderedRingOpenSelectedEigenlineProjectorRows_eq_haar
    {X : Type*} [MeasurableSpace X] (hL : 4 ≤ L)
    (ordinaryOpen left : I → Bool) {s : I → A → Index} (hs : ∀ j, Measurable (s j))
    (hsInv : ∀ j U x, s j (unitaryBlockConjugation U x) = s j x)
    {b : I → A → Fin L} (hb : ∀ j, Measurable (b j))
    (hbInv : ∀ j U x, b j (unitaryBlockConjugation U x) = b j x)
    {g : A → X} (hg : Measurable g) (hgInv : ∀ U x, g (unitaryBlockConjugation U x) = g x) :
    observationLaw (matrixLaw (n + 2) L) (hg.prodMk
      (measurable_orderedRingOpenSelectedEigenlineProjectorRows ordinaryOpen left hs hb)) =
      observationLaw ((matrixLaw (n + 2) L).prod (blockUnitaryHaar (n + 2) L))
        ((hg.comp measurable_fst).prodMk (continuous_complexProjectionRowProjectors.measurable.comp
          (measurable_orderedScaledHaarSharedBlockProjectionRows (measurable_pi_iff.mpr hb)
            (measurable_conjugateBlockDirections (measurable_ringOpenSelectedNormalizedDirections ordinaryOpen left hs hb))))) := by
  let μ := matrixLaw (n + 2) L
  let ν := blockUnitaryHaar (n + 2) L
  let a := conjugateBlockDirections (ringOpenSelectedNormalizedDirections ordinaryOpen left s b)
  let e (_ : Fin L) := Embedding.refl (Fin (n + 2))
  let F (x : A) := (g x, selectedRingOpenEigenlineProjectorRows ordinaryOpen left s b e x)
  let D (p : A × H) := (g p.1, complexProjectionRowProjectors
    (scaledHaarSharedBlockProjectionRows (fun j ↦ b j p.1) (a p.1) e p.2))
  let T (p : X × (Fin (n + 2) × Fin (n + 2) → I → ℂ)) := (p.1, padFiniteProjectorRows p.2)
  have hF : Measurable F := hg.prodMk (measurable_selectedRingOpenEigenlineProjectorRows ordinaryOpen left hs hb e)
  have hD : Measurable D := (hg.comp measurable_fst).prodMk (continuous_complexProjectionRowProjectors.measurable.comp
    (measurable_scaledHaarSharedBlockProjectionRows (measurable_pi_iff.mpr hb)
      (measurable_conjugateBlockDirections (measurable_ringOpenSelectedNormalizedDirections ordinaryOpen left hs hb)) e))
  have hT : Measurable T := measurable_fst.prodMk ((measurable_padFiniteProjectorRows (n + 2)).comp measurable_snd)
  have hExact : μ.map F = (μ.prod ν).map D :=
    congrArg ProbabilityMeasure.toMeasure
      (observationLaw_selectedRingOpenEigenlineProjectorRows_eq_haar hL ordinaryOpen left hs hsInv hb hbInv hg hgInv e)
  have hRead : T ∘ D = fun p : A × H ↦ (g p.1, complexProjectionRowProjectors
      (orderedScaledHaarSharedBlockProjectionRows (fun j ↦ b j p.1) (a p.1) p.2)) := by
    funext p
    exact Prod.ext rfl (padFiniteProjectorRows_complexProjectionRowProjectors _)
  apply ProbabilityMeasure.toMeasure_injective
  change μ.map (T ∘ F) = (μ.prod ν).map (fun p : A × H ↦ (g p.1,
    complexProjectionRowProjectors (orderedScaledHaarSharedBlockProjectionRows (fun j ↦ b j p.1) (a p.1) p.2)))
  rw [← Measure.map_map hT hF, hExact, Measure.map_map hT hD, hRead]

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

def orderedGaussianProjectionProjectorGeometryLaw (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2))) :
    ProbabilityMeasure (X × (ℕ × ℕ → I → ℂ)) :=
  (orderedComplexGaussianProjectionRowsWithGeometryLaw Q).map (fun p ↦ (p.1, complexProjectionRowProjectors p.2))

set_option maxHeartbeats 10000000 in
theorem tendsto_orderedRingOpenSelectedEigenlineProjectorRows_with_geometry [PseudoMetrizableSpace X]
    (W L : ℕ → ℕ) (hW : Tendsto W atTop atTop) (hL : ∀ n, 4 ≤ L n)
    (ordinaryOpen left : I → Bool)
    {s : ∀ n, I → BandMatrix (W n + 2) (L n) → Fin (Fintype.card (Site (W n + 2) (L n)))}
    (hs : ∀ n j, Measurable (s n j)) (hsInv : ∀ n j U x, s n j (unitaryBlockConjugation U x) = s n j x)
    {b : ∀ n, I → BandMatrix (W n + 2) (L n) → Fin (L n)} (hb : ∀ n j, Measurable (b n j))
    (hbInv : ∀ n j U x, b n j (unitaryBlockConjugation U x) = b n j x)
    {g : ∀ n, BandMatrix (W n + 2) (L n) → X} (hg : ∀ n, Measurable (g n))
    (hgInv : ∀ n U x, g n (unitaryBlockConjugation U x) = g n x)
    {Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2))}
    (hCov : Tendsto (fun n ↦ observationLaw (matrixLaw (W n + 2) (L n)) ((hg n).prodMk
      ((continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp
        (measurable_directionsSupportedOnSelectedBlocks (measurable_pi_iff.mpr (hb n))
          (measurable_conjugateBlockDirections
            (measurable_ringOpenSelectedNormalizedDirections ordinaryOpen left (hs n) (hb n))))))) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw (matrixLaw (W n + 2) (L n)) ((hg n).prodMk
      (measurable_orderedRingOpenSelectedEigenlineProjectorRows ordinaryOpen left (hs n) (hb n))))
      atTop (𝓝 (orderedGaussianProjectionProjectorGeometryLaw Q)) := by
  let a n := conjugateBlockDirections (ringOpenSelectedNormalizedDirections ordinaryOpen left (s n) (b n))
  let B n (x : BandMatrix (W n + 2) (L n)) j := b n j x
  have ha n : Measurable (a n) := measurable_conjugateBlockDirections
    (measurable_ringOpenSelectedNormalizedDirections ordinaryOpen left (hs n) (hb n))
  have hB n : Measurable (B n) := measurable_pi_iff.mpr (hb n)
  have h := tendsto_orderedScaledHaarSharedBlockProjectionRows_with_geometry W L hW
    (fun n ↦ matrixLaw (W n + 2) (L n)) hg hB ha hCov
  let T (p : X × (ℕ → I → ℂ)) := (p.1, complexProjectionRowProjectors p.2)
  have hT : Continuous T := continuous_fst.prodMk (continuous_complexProjectionRowProjectors.comp continuous_snd)
  have hMap := (ProbabilityMeasure.continuous_map hT).continuousAt.tendsto.comp h
  refine hMap.congr fun n ↦ ?_
  rw [observationLaw_orderedRingOpenSelectedEigenlineProjectorRows_eq_haar (hL n) ordinaryOpen left
    (hs n) (hsInv n) (hb n) (hbInv n) (hg n) (hgInv n)]
  exact ProbabilityMeasure.toMeasure_injective (Measure.map_map hT.measurable
    (((hg n).comp measurable_fst).prodMk (measurable_orderedScaledHaarSharedBlockProjectionRows (hB n) (ha n))))

end NHBandPoisson
