module

public import NHBandPoisson.OrderedHaarBlockReadoutSubsequence
public import NHBandPoisson.SeparatedRingOpenOrderedBorelCountGeometryLaw
public import NHBandPoisson.SeparatedRingOpenBothScaleOrderedBorelCountGeometryLaw
public import NHBandPoisson.OpenBlockUnitary
public import NHBandPoisson.ConditionedPairedEigenlineCoordinateCovariance

/-! Apply a common block rotation to the periodic matrix and its open
view. Their selected eigenline rows use the same rotation within a
shared block. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1200000

namespace NHBandPoisson

variable {I : Type*} [Fintype I]
variable {n L : ℕ}

local notation "A" => BandMatrix (n + 2) L
local notation "Index" => Fin (Fintype.card (Site (n + 2) L))

theorem cutPairView_unitaryBlockConjugation {W L : ℕ} (U : BlockUnitaryFamily W L) (x : BandMatrix W L) (b : Bool) :
    cutPairView (unitaryBlockConjugation U x) b = unitaryBlockConjugation U (cutPairView x b) := by
  cases b
  · rfl
  · exact cutPeriodicWrap_diagonalBlock_conjugation (fun i ↦ (U i).val) x

theorem locallyUnfoldedSeparatedOrderedCountGeometry_unitaryBlockConjugation {C : Type*} {W L : ℕ}
    (s : C → ℝ) (v : C → ℂ) (B : C → ℕ → Set ℂ) (U : BlockUnitaryFamily W L) (x : BandMatrix W L) :
    locallyUnfoldedSeparatedOrderedCountGeometry s v B (unitaryBlockConjugation U x) =
      locallyUnfoldedSeparatedOrderedCountGeometry s v B x := by
  have hSpec := orderedEigenvalues_eq_of_charpoly_eq (charpoly_unitaryBlockConjugation U x)
  refine Prod.ext ?_ ?_
  · funext c j
    change rankedUnfoldedBandSpectrum (s c) (v c) (unitaryBlockConjugation U x) j =
      rankedUnfoldedBandSpectrum (s c) (v c) x j
    simp only [rankedUnfoldedBandSpectrum, hSpec]
  · funext c j
    change scaledBandWindowCount (s c) (v c) (B c j) (unitaryBlockConjugation U x) =
      scaledBandWindowCount (s c) (v c) (B c j) x
    simp only [scaledBandWindowCount, hSpec]

theorem ringOpenSeparatedCountGeometry_unitaryBlockConjugation {C : Type*} {W L : ℕ}
    (s : ℝ) (v : C → ℂ) (B : C → ℕ → Set ℂ) (U : BlockUnitaryFamily W L) (x : BandMatrix W L) :
    ringOpenSeparatedCountGeometry s v B (unitaryBlockConjugation U x) =
      ringOpenSeparatedCountGeometry s v B x := by
  funext b
  change locallyUnfoldedSeparatedOrderedCountGeometry (fun _ ↦ s) v B (cutPairView (unitaryBlockConjugation U x) b) = _
  rw [cutPairView_unitaryBlockConjugation]
  exact locallyUnfoldedSeparatedOrderedCountGeometry_unitaryBlockConjugation (fun _ ↦ s) v B U (cutPairView x b)

theorem ringOpenBothScaleSeparatedCountGeometry_unitaryBlockConjugation {C : Type*} {W L : ℕ}
    (t : Bool → C → ℝ) (v : C → ℂ) (B : C → ℕ → Set ℂ) (U : BlockUnitaryFamily W L) (x : BandMatrix W L) :
    ringOpenBothScaleSeparatedCountGeometry t v B (unitaryBlockConjugation U x) =
      ringOpenBothScaleSeparatedCountGeometry t v B x := by
  funext p
  change locallyUnfoldedSeparatedOrderedCountGeometry (t p.2) v B (cutPairView (unitaryBlockConjugation U x) p.1) = _
  rw [cutPairView_unitaryBlockConjugation]
  exact locallyUnfoldedSeparatedOrderedCountGeometry_unitaryBlockConjugation (t p.2) v B U (cutPairView x p.1)

theorem ae_matrixLaw_hasPositiveOrientedBlockRepresentatives_cutPairView {W L : ℕ} (hW : 0 < W) (hL : 4 ≤ L) :
    ∀ᵐ x ∂matrixLaw W L, ∀ e, HasPositiveOrientedBlockRepresentatives (cutPairView x e) := by
  have hPos (b : Bool) := ae_gaussianBlockBandLaw_hasPositiveOrientedBlockRepresentatives b hW hL
  have hCut := measurePreserving_cutPeriodicWrap W L
  have hOpen : ∀ᵐ x ∂matrixLaw W L, HasPositiveOrientedBlockRepresentatives (cutPeriodicWrap x) :=
    hCut.quasiMeasurePreserving.ae (hPos true)
  filter_upwards [hPos false, hOpen] with x hx hy b
  cases b
  · exact hx
  · exact hy

def ringOpenSelectedNormalizedDirections (ordinaryOpen left : I → Bool) (s : I → A → Index)
    (b : I → A → Fin L) (x : A) : I → Fin (n + 2) → ℂ :=
  fun j ↦ selectedNormalizedBlockDirections left s (fun _ ↦ b j x) (cutPairView x (ordinaryOpen j)) j

theorem measurable_ringOpenSelectedNormalizedDirections
    (ordinaryOpen left : I → Bool) {s : I → A → Index} (hs : ∀ j, Measurable (s j))
    {b : I → A → Fin L} (hb : ∀ j, Measurable (b j)) :
    Measurable (ringOpenSelectedNormalizedDirections ordinaryOpen left s b) := by
  apply measurable_pi_iff.mpr
  intro j
  apply measurable_selectedReadout (f := fun b₀ x ↦
    selectedNormalizedBlockDirections left s (fun _ ↦ b₀) (cutPairView x (ordinaryOpen j)) j) (hb j)
  intro b₀
  exact (measurable_pi_apply j).comp ((measurable_selectedNormalizedBlockDirections left hs measurable_const).comp
    (measurable_cutPairView _ _ (ordinaryOpen j)))

theorem directionLengthSq_ringOpenSelectedNormalizedDirections_eq_one
    (ordinaryOpen left : I → Bool) (s : I → A → Index) (b : I → A → Fin L)
    {x : A} (hx : ∀ e, HasPositiveOrientedBlockRepresentatives (cutPairView x e)) (j : I) :
    directionLengthSq (ringOpenSelectedNormalizedDirections ordinaryOpen left s b x j) = 1 :=
  directionLengthSq_selectedNormalizedBlockDirections_eq_one left s (fun _ ↦ b j x) (hx _) j

def orderedRingOpenSelectedEigenlineRows (ordinaryOpen left : I → Bool) (s : I → A → Index)
    (b : I → A → Fin L) (x : A) (r : ℕ) (j : I) : ℝ :=
  if hr : r < n + 2 then ((n + 2 : ℕ) : ℝ) *
    selectedOrientedEigenlineCoordinateShare (left j) (s j) (b j x) ⟨r, hr⟩ (cutPairView x (ordinaryOpen j))
  else 0

omit [Fintype I] in
theorem measurable_orderedRingOpenSelectedEigenlineRows
    (ordinaryOpen left : I → Bool) {s : I → A → Index} (hs : ∀ j, Measurable (s j))
    {b : I → A → Fin L} (hb : ∀ j, Measurable (b j)) :
    Measurable (orderedRingOpenSelectedEigenlineRows ordinaryOpen left s b) := by
  apply measurable_pi_iff.mpr
  intro r
  apply measurable_pi_iff.mpr
  intro j
  by_cases hr : r < n + 2
  · simp only [orderedRingOpenSelectedEigenlineRows, dite_eq_left hr]
    apply measurable_const.mul
    apply measurable_selectedReadout (f := fun b₀ x ↦
      selectedOrientedEigenlineCoordinateShare (left j) (s j) b₀ ⟨r, hr⟩ (cutPairView x (ordinaryOpen j))) (hb j)
    intro b₀
    exact (measurable_selectedOrientedEigenlineCoordinateShare (left j) (hs j) b₀ ⟨r, hr⟩).comp
      (measurable_cutPairView _ _ (ordinaryOpen j))
  · simp only [orderedRingOpenSelectedEigenlineRows, dite_eq_right hr]
    exact measurable_const

set_option maxHeartbeats 4000000 in
omit [Fintype I] in
theorem orderedRingOpenSelectedEigenlineRows_unitaryBlockConjugation
    (ordinaryOpen left : I → Bool) (s : I → A → Index)
    (hsInv : ∀ j U x, s j (unitaryBlockConjugation U x) = s j x)
    (b : I → A → Fin L) (hbInv : ∀ j U x, b j (unitaryBlockConjugation U x) = b j x)
    {x : A} (hx : ∀ e, HasPositiveOrientedBlockRepresentatives (cutPairView x e))
    (U : BlockUnitaryFamily (n + 2) L) (r : Fin (n + 2)) (j : I) :
    orderedRingOpenSelectedEigenlineRows ordinaryOpen left s b (unitaryBlockConjugation U x) r.val j =
      ((n + 2 : ℕ) : ℝ) * unitaryRotatedCoordinateShare
        (ringOpenSelectedNormalizedDirections ordinaryOpen left s b x j) r (U (b j x)) := by
  let y := cutPairView x (ordinaryOpen j)
  obtain ⟨v, hv, hvb⟩ := hx (ordinaryOpen j) (left j) (s j y)
  let z := (indexedOrientedEigenpair (left j) (s j y) y).1
  have hP : indexedOrientedEigenpair (left j) (s j y) y = (z, lineProjector v) := Prod.ext rfl hv
  obtain ⟨phase, hPhase, hDir⟩ := normalizedBlockProjectorDirection_lineProjector (b j x) (hvb (b j x))
  simp only [orderedRingOpenSelectedEigenlineRows, dite_eq_left r.isLt, cutPairView_unitaryBlockConjugation, hbInv]
  change _ = ((n + 2 : ℕ) : ℝ) * unitaryRotatedCoordinateShare
    (normalizedBlockProjectorDirection (b j x) (indexedOrientedEigenpair (left j) (s j y) y).2) r (U (b j x))
  simp only [selectedOrientedEigenlineCoordinateShare, hsInv]
  rw [indexedOrientedEigenpair_unitaryBlockConjugation, hP,
    unitaryBlockMark_lineProjector_coordinateShare_eq n z v hvb (b j x) r U, hDir,
    unitaryRotatedCoordinateShare_unit_phase hPhase]

theorem ae_ringOpenSelectedNormalizedDirections_and_orderedRows
    (hL : 4 ≤ L) (ordinaryOpen left : I → Bool) (s : I → A → Index)
    (hsInv : ∀ j U x, s j (unitaryBlockConjugation U x) = s j x)
    (b : I → A → Fin L) (hbInv : ∀ j U x, b j (unitaryBlockConjugation U x) = b j x) :
    ∀ᵐ x ∂matrixLaw (n + 2) L,
      (∀ j, directionLengthSq (ringOpenSelectedNormalizedDirections ordinaryOpen left s b x j) = 1) ∧
      ∀ U (r : Fin (n + 2)) j,
        orderedRingOpenSelectedEigenlineRows ordinaryOpen left s b (unitaryBlockConjugation U x) r.val j =
          ((n + 2 : ℕ) : ℝ) * unitaryRotatedCoordinateShare
            (ringOpenSelectedNormalizedDirections ordinaryOpen left s b x j) r (U (b j x)) := by
  filter_upwards [ae_matrixLaw_hasPositiveOrientedBlockRepresentatives_cutPairView
    (by omega : 0 < n + 2) hL] with x hx
  exact ⟨directionLengthSq_ringOpenSelectedNormalizedDirections_eq_one ordinaryOpen left s b hx,
    orderedRingOpenSelectedEigenlineRows_unitaryBlockConjugation ordinaryOpen left s hsInv b hbInv hx⟩

end NHBandPoisson
