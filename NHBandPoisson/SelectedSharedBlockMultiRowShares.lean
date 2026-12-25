module

public import NHBandPoisson.SelectedSharedBlockEigenlineShares
public import NHBandPoisson.SelectedMultiRowEigenlineShares
public import NHBandPoisson.HaarSharedBlockProjectionRows

/-! Each eigenline selects its own block and is read in a prescribed
finite set of distinct rows within that block. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I R : Type*} [Fintype I] [Fintype R]
variable {n L : ℕ}

local notation "A" => BandMatrix (n + 2) L
local notation "Index" => Fin (Fintype.card (Site (n + 2) L))

def conjSelectedNormalizedSharedBlockDirections (left : I → Bool) (s : I → A → Index)
    (b : I → A → Fin L) (x : A) : I → Fin (n + 2) → ℂ :=
  fun j ↦ conjSelectedNormalizedBlockDirections left s (b j) x j

theorem measurable_conjSelectedNormalizedSharedBlockDirections
    (left : I → Bool) {s : I → A → Index} (hs : ∀ j, Measurable (s j))
    {b : I → A → Fin L} (hb : ∀ j, Measurable (b j)) :
    Measurable (conjSelectedNormalizedSharedBlockDirections left s b) :=
  measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).comp
    (measurable_conjSelectedNormalizedBlockDirections left hs (hb j))

theorem directionLengthSq_conjSelectedNormalizedSharedBlockDirections_eq_one
    (left : I → Bool) (s : I → A → Index) (b : I → A → Fin L)
    {x : A} (hx : HasPositiveOrientedBlockRepresentatives x) (j : I) :
    directionLengthSq (conjSelectedNormalizedSharedBlockDirections left s b x j) = 1 :=
  directionLengthSq_conjSelectedNormalizedBlockDirections_eq_one left s (b j) hx j

def selectedScaledSharedBlockMultiRowShares (left : I → Bool) (s : I → A → Index)
    (b : I → A → Fin L) (e : Fin L → R ↪ Fin (n + 2)) (x : A) : Matrix R I ℝ :=
  fun r ↦ selectedScaledSharedBlockEigenlineShares left s b (fun k ↦ e k r) x

theorem measurable_selectedScaledSharedBlockMultiRowShares
    (left : I → Bool) {s : I → A → Index} (hs : ∀ j, Measurable (s j))
    {b : I → A → Fin L} (hb : ∀ j, Measurable (b j)) (e : Fin L → R ↪ Fin (n + 2)) :
    Measurable (selectedScaledSharedBlockMultiRowShares left s b e) :=
  measurable_pi_iff.mpr fun r ↦ measurable_selectedScaledSharedBlockEigenlineShares left hs hb (fun k ↦ e k r)

variable [DecidableEq I] [DecidableEq R]

set_option maxHeartbeats 4500000 in
theorem observationLaw_selectedScaledSharedBlockMultiRowShares_eq_haar
    {X : Type*} [MeasurableSpace X]
    (μ : Measure A) [IsProbabilityMeasure μ]
    (hμ : ∀ U : BlockUnitaryFamily (n + 2) L, μ.map (unitaryBlockConjugation U) = μ)
    (hSupport : ∀ᵐ x ∂μ, HasPositiveOrientedBlockRepresentatives x)
    (left : I → Bool) {s : I → A → Index} (hs : ∀ j, Measurable (s j))
    (hsInv : ∀ j U x, s j (unitaryBlockConjugation U x) = s j x)
    {g : A → X} (hg : Measurable g) (hgInv : ∀ U x, g (unitaryBlockConjugation U x) = g x)
    {b : I → A → Fin L} (hb : ∀ j, Measurable (b j))
    (hbInv : ∀ j U x, b j (unitaryBlockConjugation U x) = b j x)
    (e : Fin L → R ↪ Fin (n + 2)) :
    observationLaw μ (hg.prodMk (measurable_selectedScaledSharedBlockMultiRowShares left hs hb e)) =
      observationLaw (μ.prod (blockUnitaryHaar (n + 2) L))
        ((hg.comp measurable_fst).prodMk (continuous_squaredProjectionRows.measurable.comp
          (measurable_scaledHaarSharedBlockProjectionRows (measurable_pi_iff.mpr hb)
            (measurable_conjSelectedNormalizedSharedBlockDirections left hs hb) e))) := by
  let B := BlockUnitaryFamily (n + 2) L
  let ν := blockUnitaryHaar (n + 2) L
  let ρ (p : A × B) := unitaryBlockConjugation p.2 p.1
  let T := selectedScaledSharedBlockMultiRowShares left s b e
  let a := conjSelectedNormalizedSharedBlockDirections left s b
  let F (p : A × B) := T (ρ p)
  let G (p : A × B) := squaredProjectionRows (scaledHaarSharedBlockProjectionRows (fun j ↦ b j p.1) (a p.1) e p.2)
  have hρ : Measurable ρ := measurable_unitaryBlockConjugation_joint
  have hρMap : (μ.prod ν).map ρ = μ := map_prod_stateEndomorphism_of_invariant μ ν ρ hρ hμ
  have hT : Measurable T := measurable_selectedScaledSharedBlockMultiRowShares left hs hb e
  have hF : Measurable F := hT.comp hρ
  have hG : Measurable G := continuous_squaredProjectionRows.measurable.comp
    (measurable_scaledHaarSharedBlockProjectionRows (measurable_pi_iff.mpr hb)
      (measurable_conjSelectedNormalizedSharedBlockDirections left hs hb) e)
  have hRead : ∀ᵐ p ∂μ.prod ν, F p = G p := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hF hG)).2
    filter_upwards [hSupport] with x hx
    apply ae_of_all
    intro U
    ext r j
    let d := selectedNormalizedSharedBlockDirections left s b x
    change F (x, U) r j = squaredProjectionRows
      (scaledHaarProjectionRows (fun k l ↦ conj (d k l)) (e (b j x)) (U (b j x))) r j
    rw [squaredProjectionRows_scaledHaarProjectionRows_conj]
    obtain ⟨v, hv, hvb⟩ := hx (left j) (s j x)
    let z := (indexedOrientedEigenpair (left j) (s j x) x).1
    have hP : indexedOrientedEigenpair (left j) (s j x) x = (z, lineProjector v) := Prod.ext rfl hv
    obtain ⟨phase, hPhase, hDir⟩ := normalizedBlockProjectorDirection_lineProjector (b j x) (hvb (b j x))
    dsimp only [F, T, ρ, selectedScaledSharedBlockMultiRowShares, scaledHaarSameRowProjectionFamily,
      selectedScaledSharedBlockEigenlineShares, selectedOrientedEigenlineCoordinateShare,
      d, selectedNormalizedSharedBlockDirections, selectedNormalizedBlockDirections]
    rw [hsInv, hbInv, indexedOrientedEigenpair_unitaryBlockConjugation, hP,
      unitaryBlockMark_lineProjector_coordinateShare_eq n z v hvb (b j x) (e (b j x) r) U, hDir,
      unitaryRotatedCoordinateShare_unit_phase hPhase]
  apply ProbabilityMeasure.toMeasure_injective
  change μ.map (fun x ↦ (g x, T x)) = (μ.prod ν).map (fun p ↦ (g p.1, G p))
  calc
    _ = ((μ.prod ν).map ρ).map (fun x ↦ (g x, T x)) := by rw [hρMap]
    _ = (μ.prod ν).map (fun p : A × B ↦ (g p.1, F p)) := by
      rw [Measure.map_map (hg.prodMk hT) hρ]
      congr 1
      funext p
      exact Prod.ext (hgInv p.2 p.1) rfl
    _ = _ := by
      have hRead' : (fun p : A × B ↦ (g p.1, F p)) =ᵐ[μ.prod ν] (fun p ↦ (g p.1, G p)) :=
        hRead.mono fun p hp ↦ Prod.ext rfl hp
      exact Measure.map_congr hRead' 

end NHBandPoisson
