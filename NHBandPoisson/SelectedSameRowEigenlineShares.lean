module

public import NHBandPoisson.HaarSameRowProjectionFamily
public import NHBandPoisson.NormalizedBlockProjectorDirection
public import NHBandPoisson.SelectedEigenlinePairedShareLaw

/-! Several selected eigenlines in one block share the same spherical
Gaussian readout. The particular measurable phases chosen for their
block directions disappear when taking squared moduli. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Matrix

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I]
variable {n L : ℕ}

local notation "A" => BandMatrix (n + 2) L
local notation "Index" => Fin (Fintype.card (Site (n + 2) L))
local notation "C" => (Fin (n + 2) → ℂ)

def selectedNormalizedBlockDirections (left : I → Bool) (s : I → A → Index)
    (b : A → Fin L) (x : A) : I → C :=
  fun j ↦ normalizedBlockProjectorDirection (b x) (indexedOrientedEigenpair (left j) (s j x) x).2

theorem measurable_selectedNormalizedBlockDirections
    (left : I → Bool) {s : I → A → Index} (hs : ∀ j, Measurable (s j))
    {b : A → Fin L} (hb : Measurable b) :
    Measurable (selectedNormalizedBlockDirections left s b) := by
  apply Measurable.of_eval
  intro j
  have hP : Measurable (fun x : A ↦ (indexedOrientedEigenpair (left j) (s j x) x).2) :=
    measurable_snd.comp (measurable_selectedReadout (hs j) (measurable_indexedOrientedEigenpair (left j)))
  apply measurable_selectedReadout (f := fun b₀ x ↦
    normalizedBlockProjectorDirection b₀ (indexedOrientedEigenpair (left j) (s j x) x).2) hb
  intro b₀
  exact (measurable_normalizedBlockProjectorDirection b₀).comp hP

theorem directionLengthSq_selectedNormalizedBlockDirections_eq_one
    (left : I → Bool) (s : I → A → Index) (b : A → Fin L)
    {x : A} (hx : HasPositiveOrientedBlockRepresentatives x) (j : I) :
    directionLengthSq (selectedNormalizedBlockDirections left s b x j) = 1 := by
  obtain ⟨v, hv, hvb⟩ := hx (left j) (s j x)
  obtain ⟨e, he, hRead⟩ := normalizedBlockProjectorDirection_lineProjector (b x) (hvb (b x))
  have hV : (fun k ↦ v (b x, k)) ≠ 0 :=
    fun h ↦ (hvb (b x)).ne' ((directionLengthSq_eq_zero_iff _).mpr h)
  unfold selectedNormalizedBlockDirections
  rw [hv, hRead, directionLengthSq_smul, he, directionLengthSq_normalizedGaussianDirection hV, one_pow, one_mul]

def selectedScaledSameRowEigenlineShares (left : I → Bool) (s : I → A → Index)
    (b : A → Fin L) (i : Fin (n + 2)) (x : A) : I → ℝ :=
  fun j ↦ ((n + 2 : ℕ) : ℝ) * selectedOrientedEigenlineCoordinateShare (left j) (s j) (b x) i x

theorem measurable_selectedScaledSameRowEigenlineShares
    (left : I → Bool) {s : I → A → Index} (hs : ∀ j, Measurable (s j))
    {b : A → Fin L} (hb : Measurable b) (i : Fin (n + 2)) :
    Measurable (selectedScaledSameRowEigenlineShares left s b i) := by
  apply Measurable.of_eval
  intro j
  apply measurable_selectedReadout (f := fun b₀ x ↦ ((n + 2 : ℕ) : ℝ) *
    selectedOrientedEigenlineCoordinateShare (left j) (s j) b₀ i x) hb
  intro b₀
  exact measurable_const.mul (measurable_selectedOrientedEigenlineCoordinateShare (left j) (hs j) b₀ i)

def gaussianNormalizedSelectedBlockShares (left : I → Bool) (s : I → A → Index)
    (b : A → Fin L) (p : A × C) : I → ℝ :=
  normalizedProjectionFamily n (selectedNormalizedBlockDirections left s b p.1) p.2

set_option maxHeartbeats 2100000 in
theorem measurable_gaussianNormalizedSelectedBlockShares
    (left : I → Bool) {s : I → A → Index} (hs : ∀ j, Measurable (s j))
    {b : A → Fin L} (hb : Measurable b) :
    Measurable (gaussianNormalizedSelectedBlockShares left s b) := by
  have hPair : Measurable (fun p : A × C ↦ (selectedNormalizedBlockDirections left s b p.1, p.2)) :=
    ((measurable_selectedNormalizedBlockDirections left hs hb).comp measurable_fst).prodMk measurable_snd
  change Measurable ((fun p : (I → C) × C ↦ normalizedProjectionFamily n p.1 p.2) ∘
    (fun p : A × C ↦ (selectedNormalizedBlockDirections left s b p.1, p.2)))
  exact (measurable_normalizedProjectionFamily_joint (I := I) n).comp hPair

set_option maxHeartbeats 3900000 in
theorem observationLaw_selectedScaledSameRowEigenlineShares_eq_gaussian
    {X : Type*} [MeasurableSpace X]
    (μ : Measure A) [IsProbabilityMeasure μ]
    (hμ : ∀ U : BlockUnitaryFamily (n + 2) L, μ.map (unitaryBlockConjugation U) = μ)
    (hSupport : ∀ᵐ x ∂μ, HasPositiveOrientedBlockRepresentatives x)
    (left : I → Bool) {s : I → A → Index} (hs : ∀ j, Measurable (s j))
    (hsInv : ∀ j U x, s j (unitaryBlockConjugation U x) = s j x)
    {g : A → X} (hg : Measurable g) (hgInv : ∀ U x, g (unitaryBlockConjugation U x) = g x)
    {b : A → Fin L} (hb : Measurable b) (hbInv : ∀ U x, b (unitaryBlockConjugation U x) = b x)
    (i : Fin (n + 2)) :
    observationLaw μ (hg.prodMk (measurable_selectedScaledSameRowEigenlineShares left hs hb i)) =
      observationLaw (μ.prod (Measure.pi (fun _ : Fin (n + 2) ↦ circularGaussian (1 / 2))))
        ((hg.comp measurable_fst).prodMk (measurable_gaussianNormalizedSelectedBlockShares left hs hb)) := by
  let B := BlockUnitaryFamily (n + 2) L
  let ν := blockUnitaryHaar (n + 2) L
  let κ := Measure.pi (fun _ : Fin (n + 2) ↦ circularGaussian (1 / 2))
  let ρ (p : A × B) := unitaryBlockConjugation p.2 p.1
  let T := selectedScaledSameRowEigenlineShares left s b i
  let a := selectedNormalizedBlockDirections left s b
  let F (p : A × B) := T (ρ p)
  let G := gaussianNormalizedSelectedBlockShares left s b
  have hρ : Measurable ρ := measurable_unitaryBlockConjugation_joint
  have hρMap : (μ.prod ν).map ρ = μ := map_prod_stateEndomorphism_of_invariant μ ν ρ hρ hμ
  have hT : Measurable T := measurable_selectedScaledSameRowEigenlineShares left hs hb i
  have hF : Measurable F := hT.comp hρ
  have hG : Measurable G := measurable_gaussianNormalizedSelectedBlockShares left hs hb
  have hFibre : ∀ᵐ x ∂μ, ν.map (fun U : B ↦ F (x, U)) = κ.map (fun z : C ↦ G (x, z)) := by
    filter_upwards [hSupport] with x hx
    have hRead : (fun U : B ↦ F (x, U)) =
        scaledHaarSameRowProjectionFamily n (a x) i ∘ Function.eval (b x) := by
      funext U j
      obtain ⟨v, hv, hvb⟩ := hx (left j) (s j x)
      let z := (indexedOrientedEigenpair (left j) (s j x) x).1
      have hP : indexedOrientedEigenpair (left j) (s j x) x = (z, lineProjector v) := Prod.ext rfl hv
      obtain ⟨e, he, ha⟩ := normalizedBlockProjectorDirection_lineProjector (b x) (hvb (b x))
      dsimp only [F, T, ρ, Function.comp_apply, Function.eval, scaledHaarSameRowProjectionFamily, a,
        selectedScaledSameRowEigenlineShares, selectedOrientedEigenlineCoordinateShare, selectedNormalizedBlockDirections]
      rw [hsInv, hbInv, indexedOrientedEigenpair_unitaryBlockConjugation, hP,
        unitaryBlockMark_lineProjector_coordinateShare_eq n z v hvb (b x) i U, ha,
        unitaryRotatedCoordinateShare_unit_phase he]
    have hEval := measurePreserving_eval (fun _ : Fin L ↦ complexUnitaryHaar (Fin (n + 2))) (b x)
    rw [hRead, ← Measure.map_map (continuous_scaledHaarSameRowProjectionFamily n (a x) i).measurable hEval.measurable,
      show ν.map (Function.eval (b x)) = complexUnitaryHaar (Fin (n + 2)) from hEval.map_eq,
      map_scaledHaarSameRowProjectionFamily_eq_normalized]
    rfl
  apply ProbabilityMeasure.toMeasure_injective
  change μ.map (fun x ↦ (g x, T x)) = (μ.prod κ).map (fun p : A × C ↦ (g p.1, G p))
  calc
    _ = ((μ.prod ν).map ρ).map (fun x ↦ (g x, T x)) := by rw [hρMap]
    _ = (μ.prod ν).map (fun p : A × B ↦ (g p.1, F p)) := by
      rw [Measure.map_map (hg.prodMk hT) hρ]
      congr 1
      funext p
      exact Prod.ext (hgInv p.2 p.1) rfl
    _ = _ := map_prod_of_matching_fibre_laws μ ν κ hg hF hG hFibre

end NHBandPoisson
