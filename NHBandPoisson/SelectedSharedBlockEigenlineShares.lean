module

public import NHBandPoisson.SelectedSameRowEigenlineShares
public import NHBandPoisson.SharedBlockComplexGram

/-! Selected eigenlines at a chosen row of each block have a common
Gaussian vector within each block and independent Gaussian arrays across
blocks, even when the chosen block labels are random or coincide. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Matrix

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I]
variable {n L : ℕ}

local notation "A" => BandMatrix (n + 2) L
local notation "Index" => Fin (Fintype.card (Site (n + 2) L))
local notation "C" => (Fin L → Fin (n + 2) → ℂ)

def selectedNormalizedSharedBlockDirections (left : I → Bool) (s : I → A → Index)
    (b : I → A → Fin L) (x : A) : I → Fin (n + 2) → ℂ :=
  fun j ↦ selectedNormalizedBlockDirections left s (b j) x j

theorem measurable_selectedNormalizedSharedBlockDirections
    (left : I → Bool) {s : I → A → Index} (hs : ∀ j, Measurable (s j))
    {b : I → A → Fin L} (hb : ∀ j, Measurable (b j)) :
    Measurable (selectedNormalizedSharedBlockDirections left s b) :=
  Measurable.of_eval fun j ↦ (measurable_pi_apply j).comp (measurable_selectedNormalizedBlockDirections left hs (hb j))

theorem directionLengthSq_selectedNormalizedSharedBlockDirections_eq_one
    (left : I → Bool) (s : I → A → Index) (b : I → A → Fin L)
    {x : A} (hx : HasPositiveOrientedBlockRepresentatives x) (j : I) :
    directionLengthSq (selectedNormalizedSharedBlockDirections left s b x j) = 1 :=
  directionLengthSq_selectedNormalizedBlockDirections_eq_one left s (b j) hx j

def selectedScaledSharedBlockEigenlineShares (left : I → Bool) (s : I → A → Index)
    (b : I → A → Fin L) (i : Fin L → Fin (n + 2)) (x : A) : I → ℝ :=
  fun j ↦ ((n + 2 : ℕ) : ℝ) * selectedOrientedEigenlineCoordinateShare (left j) (s j) (b j x) (i (b j x)) x

theorem measurable_selectedScaledSharedBlockEigenlineShares
    (left : I → Bool) {s : I → A → Index} (hs : ∀ j, Measurable (s j))
    {b : I → A → Fin L} (hb : ∀ j, Measurable (b j)) (i : Fin L → Fin (n + 2)) :
    Measurable (selectedScaledSharedBlockEigenlineShares left s b i) := by
  apply Measurable.of_eval
  intro j
  apply measurable_selectedReadout (f := fun b₀ x ↦ ((n + 2 : ℕ) : ℝ) *
    selectedOrientedEigenlineCoordinateShare (left j) (s j) b₀ (i b₀) x) (hb j)
  intro b₀
  exact measurable_const.mul (measurable_selectedOrientedEigenlineCoordinateShare (left j) (hs j) b₀ (i b₀))

theorem measurable_eval_selectedBlockArray {Ω : Type*} [MeasurableSpace Ω]
    {b : Ω → Fin L} (hb : Measurable b) :
    Measurable (fun p : Ω × C ↦ p.2 (b p.1)) :=
  measurable_selectedReadout (f := fun j (p : Ω × C) ↦ p.2 j) (hb.comp measurable_fst)
    (fun j ↦ (measurable_pi_apply j).comp measurable_snd)

set_option maxHeartbeats 2800000 in
theorem measurable_normalizedSharedBlockProjectionFamily_of_selectors
    {Ω : Type*} [MeasurableSpace Ω] {b : I → Ω → Fin L} (hb : ∀ j, Measurable (b j))
    {a : Ω → I → Fin (n + 2) → ℂ} (ha : Measurable a) :
    Measurable (fun p : Ω × C ↦ normalizedSharedBlockProjectionFamily (n := n) (L := L)
      (fun j ↦ b j p.1) (a p.1) p.2) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  let D := Fin (n + 2) → ℂ
  let T (p : (I → D) × D) := normalizedProjectionFamily n p.1 p.2 j
  let S (p : Ω × C) := (a p.1, p.2 (b j p.1))
  have hS : Measurable S := (ha.comp measurable_fst).prodMk
    (measurable_eval_selectedBlockArray (n := n) (L := L) (hb j))
  have hT : Measurable T := (measurable_pi_apply j).comp
    (measurable_normalizedProjectionFamily_joint (I := I) n)
  change Measurable (T ∘ S)
  exact hT.comp hS

set_option maxHeartbeats 4400000 in
theorem observationLaw_selectedScaledSharedBlockEigenlineShares_eq_gaussian
    {X : Type*} [MeasurableSpace X]
    (μ : Measure A) [IsProbabilityMeasure μ]
    (hμ : ∀ U : BlockUnitaryFamily (n + 2) L, μ.map (unitaryBlockConjugation U) = μ)
    (hSupport : ∀ᵐ x ∂μ, HasPositiveOrientedBlockRepresentatives x)
    (left : I → Bool) {s : I → A → Index} (hs : ∀ j, Measurable (s j))
    (hsInv : ∀ j U x, s j (unitaryBlockConjugation U x) = s j x)
    {g : A → X} (hg : Measurable g) (hgInv : ∀ U x, g (unitaryBlockConjugation U x) = g x)
    {b : I → A → Fin L} (hb : ∀ j, Measurable (b j)) (hbInv : ∀ j U x, b j (unitaryBlockConjugation U x) = b j x)
    (i : Fin L → Fin (n + 2)) :
    observationLaw μ (hg.prodMk (measurable_selectedScaledSharedBlockEigenlineShares left hs hb i)) =
      observationLaw (μ.prod (gaussianBlockArrayLaw n L)) ((hg.comp measurable_fst).prodMk
        (measurable_normalizedSharedBlockProjectionFamily_of_selectors hb
          (measurable_selectedNormalizedSharedBlockDirections left hs hb))) := by
  let B := BlockUnitaryFamily (n + 2) L
  let ν := blockUnitaryHaar (n + 2) L
  let κ := gaussianBlockArrayLaw n L
  let ρ (p : A × B) := unitaryBlockConjugation p.2 p.1
  let T := selectedScaledSharedBlockEigenlineShares left s b i
  let a := selectedNormalizedSharedBlockDirections left s b
  let F (p : A × B) := T (ρ p)
  let G (p : A × C) := normalizedSharedBlockProjectionFamily (fun j ↦ b j p.1) (a p.1) p.2
  have hρ : Measurable ρ := measurable_unitaryBlockConjugation_joint
  have hρMap : (μ.prod ν).map ρ = μ := map_prod_stateEndomorphism_of_invariant μ ν ρ hρ hμ
  have hT : Measurable T := measurable_selectedScaledSharedBlockEigenlineShares left hs hb i
  have hF : Measurable F := hT.comp hρ
  have hG : Measurable G := measurable_normalizedSharedBlockProjectionFamily_of_selectors hb
    (measurable_selectedNormalizedSharedBlockDirections left hs hb)
  have hFibre : ∀ᵐ x ∂μ, ν.map (fun U : B ↦ F (x, U)) = κ.map (fun z : C ↦ G (x, z)) := by
    filter_upwards [hSupport] with x hx
    have hRead : (fun U : B ↦ F (x, U)) = scaledHaarSharedBlockProjectionFamily (fun j ↦ b j x) (a x) i := by
      funext U j
      obtain ⟨v, hv, hvb⟩ := hx (left j) (s j x)
      let z := (indexedOrientedEigenpair (left j) (s j x) x).1
      have hP : indexedOrientedEigenpair (left j) (s j x) x = (z, lineProjector v) := Prod.ext rfl hv
      obtain ⟨e, he, ha⟩ := normalizedBlockProjectorDirection_lineProjector (b j x) (hvb (b j x))
      dsimp only [F, T, ρ, scaledHaarSharedBlockProjectionFamily, a,
        selectedScaledSharedBlockEigenlineShares, selectedOrientedEigenlineCoordinateShare,
        selectedNormalizedSharedBlockDirections, selectedNormalizedBlockDirections]
      rw [hsInv, hbInv, indexedOrientedEigenpair_unitaryBlockConjugation, hP,
        unitaryBlockMark_lineProjector_coordinateShare_eq n z v hvb (b j x) (i (b j x)) U, ha,
        unitaryRotatedCoordinateShare_unit_phase he]
    rw [hRead]
    exact map_scaledHaarSharedBlockProjectionFamily (fun j ↦ b j x) (a x) i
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
