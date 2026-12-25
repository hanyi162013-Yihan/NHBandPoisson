module

public import NHBandPoisson.ConditionedPairedEigenlineCoordinateCovariance
public import NHBandPoisson.PairedShareOverlapKernelLimit
public import NHBandPoisson.MatchingFibreObservationLaw

/-! The same-row pair of shares of two selected eigenlines has the
canonical overlap kernel jointly with every invariant observation. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate Matrix

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {n L : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

local notation "Index" => Fin (Fintype.card (Site (n + 2) L))
local notation "A" => BandMatrix (n + 2) L

def selectedPairedBlockOverlap (left left' : Bool) (s t : A → Index) (b : A → Fin L) (x : A) : ℝ :=
  blockProjectorDirectionOverlap (indexedOrientedEigenpair left (s x) x).2
    (indexedOrientedEigenpair left' (t x) x).2 (b x)

set_option maxHeartbeats 3300000 in
theorem measurable_selectedPairedBlockOverlap (left left' : Bool) {s t : A → Index}
    (hs : Measurable s) (ht : Measurable t) {b : A → Fin L} (hb : Measurable b) :
    Measurable (selectedPairedBlockOverlap left left' s t b) := by
  let F (x : A) := ((indexedOrientedEigenpair left (s x) x).2, (indexedOrientedEigenpair left' (t x) x).2)
  have hFirst : Measurable (fun x : A ↦ (indexedOrientedEigenpair left (s x) x).2) :=
    measurable_snd.comp (measurable_selectedReadout hs (measurable_indexedOrientedEigenpair left))
  have hSecond : Measurable (fun x : A ↦ (indexedOrientedEigenpair left' (t x) x).2) :=
    measurable_snd.comp (measurable_selectedReadout ht (measurable_indexedOrientedEigenpair left'))
  have hF : Measurable F := hFirst.prodMk hSecond
  change Measurable (fun x : A ↦ blockProjectorDirectionOverlap (F x).1 (F x).2 (b x))
  apply measurable_selectedReadout (f := fun b₀ x ↦ blockProjectorDirectionOverlap (F x).1 (F x).2 b₀) hb
  intro b₀
  change Measurable ((fun p : A × A ↦ blockProjectorDirectionOverlap p.1 p.2 b₀) ∘ F)
  exact (measurable_blockProjectorDirectionOverlap b₀).comp hF

def selectedScaledPairedCoordinateShare (left left' : Bool) (s t : A → Index) (b : A → Fin L) (i : Fin (n + 2))
    (x : A) : ℝ × ℝ :=
  scaleCoordinatePair (n + 2 : ℕ) (selectedOrientedEigenlineCoordinateShare left s (b x) i x,
    selectedOrientedEigenlineCoordinateShare left' t (b x) i x)

theorem measurable_selectedScaledPairedCoordinateShare (left left' : Bool) {s t : A → Index}
    (hs : Measurable s) (ht : Measurable t) {b : A → Fin L} (hb : Measurable b) (i : Fin (n + 2)) :
    Measurable (selectedScaledPairedCoordinateShare left left' s t b i) := by
  apply measurable_selectedReadout (f := fun b₀ x ↦ scaleCoordinatePair (n + 2 : ℕ)
    (selectedOrientedEigenlineCoordinateShare left s b₀ i x, selectedOrientedEigenlineCoordinateShare left' t b₀ i x)) hb
  intro b₀
  exact (continuous_scaleCoordinatePair _).measurable.comp
    ((measurable_selectedOrientedEigenlineCoordinateShare left hs b₀ i).prodMk
      (measurable_selectedOrientedEigenlineCoordinateShare left' ht b₀ i))

set_option maxHeartbeats 1600000 in
theorem exists_selectedScaledPairedCoordinateShare_unitaryReadout
    (left left' : Bool) (s t : A → Index)
    (hsInv : ∀ U x, s (unitaryBlockConjugation U x) = s x)
    (htInv : ∀ U x, t (unitaryBlockConjugation U x) = t x)
    (b : A → Fin L) (hbInv : ∀ U x, b (unitaryBlockConjugation U x) = b x)
    (i : Fin (n + 2)) {x : A} (hx : HasPositiveOrientedBlockRepresentatives x) :
    ∃ v w : Fin (n + 2) → ℂ, directionLengthSq v = 1 ∧ directionLengthSq w = 1 ∧
      selectedPairedBlockOverlap left left' s t b x = ‖∑ k, conj (v k) * w k‖ ^ 2 ∧
      ∀ U : BlockUnitaryFamily (n + 2) L,
        selectedScaledPairedCoordinateShare left left' s t b i (unitaryBlockConjugation U x) =
          scaledUnitaryCoordinateSharePair n v w i (U (b x)) := by
  obtain ⟨v, hv, hvb⟩ := hx left (s x)
  obtain ⟨w, hw, hwb⟩ := hx left' (t x)
  let b₀ := b x
  let a := normalizedGaussianDirection (fun k ↦ v (b₀, k))
  let a' := normalizedGaussianDirection (fun k ↦ w (b₀, k))
  have ha : directionLengthSq a = 1 := directionLengthSq_normalizedGaussianDirection fun h ↦
    (hvb b₀).ne' ((directionLengthSq_eq_zero_iff _).mpr h)
  have ha' : directionLengthSq a' = 1 := directionLengthSq_normalizedGaussianDirection fun h ↦
    (hwb b₀).ne' ((directionLengthSq_eq_zero_iff _).mpr h)
  refine ⟨a, a', ha, ha', ?_, ?_⟩
  · unfold selectedPairedBlockOverlap
    rw [hv, hw]
    exact blockProjectorDirectionOverlap_lineProjector v w b₀
  · let z := (indexedOrientedEigenpair left (s x) x).1
    let z' := (indexedOrientedEigenpair left' (t x) x).1
    have hP : indexedOrientedEigenpair left (s x) x = (z, lineProjector v) := Prod.ext rfl hv
    have hQ : indexedOrientedEigenpair left' (t x) x = (z', lineProjector w) := Prod.ext rfl hw
    intro U
    unfold selectedScaledPairedCoordinateShare selectedOrientedEigenlineCoordinateShare
    rw [hsInv, htInv, hbInv, indexedOrientedEigenpair_unitaryBlockConjugation,
      indexedOrientedEigenpair_unitaryBlockConjugation, hP, hQ,
      unitaryBlockMark_lineProjector_coordinateShare_eq n z v hvb b₀ i U,
      unitaryBlockMark_lineProjector_coordinateShare_eq n z' w hwb b₀ i U]
    rfl

set_option maxHeartbeats 3100000 in
theorem observationLaw_selectedScaledPairedCoordinateShare_eq_overlap_kernel
    (μ : Measure A) [IsProbabilityMeasure μ]
    (hμ : ∀ U : BlockUnitaryFamily (n + 2) L, μ.map (unitaryBlockConjugation U) = μ)
    (hSupport : ∀ᵐ x ∂μ, HasPositiveOrientedBlockRepresentatives x)
    (left left' : Bool) {s t : A → Index} (hs : Measurable s) (ht : Measurable t)
    (hsInv : ∀ U x, s (unitaryBlockConjugation U x) = s x)
    (htInv : ∀ U x, t (unitaryBlockConjugation U x) = t x)
    {g : A → X} (hg : Measurable g) (hgInv : ∀ U x, g (unitaryBlockConjugation U x) = g x)
    {b : A → Fin L} (hb : Measurable b) (hbInv : ∀ U x, b (unitaryBlockConjugation U x) = b x)
    (i : Fin (n + 2)) :
    observationLaw μ (hg.prodMk (measurable_selectedScaledPairedCoordinateShare left left' hs ht hb i)) =
      finitePairedShareWithGeometryLaw n (observationLaw μ
        (hg.prodMk (measurable_selectedPairedBlockOverlap left left' hs ht hb))) := by
  let B := BlockUnitaryFamily (n + 2) L
  let C := Fin (n + 2) → ℂ
  let ν := blockUnitaryHaar (n + 2) L
  let κ := Measure.pi (fun _ : Fin (n + 2) ↦ circularGaussian (1 / 2))
  let ρ (p : A × B) := unitaryBlockConjugation p.2 p.1
  let U := selectedScaledPairedCoordinateShare left left' s t b i
  let r := selectedPairedBlockOverlap left left' s t b
  let F (p : A × B) := U (ρ p)
  let G (p : A × C) := canonicalScaledPairedGaussianShare n (r p.1) p.2
  have hρ : Measurable ρ := measurable_unitaryBlockConjugation_joint
  have hρMap : (μ.prod ν).map ρ = μ := map_prod_stateEndomorphism_of_invariant μ ν ρ hρ hμ
  have hU : Measurable U := measurable_selectedScaledPairedCoordinateShare left left' hs ht hb i
  have hr : Measurable r := measurable_selectedPairedBlockOverlap left left' hs ht hb
  have hF : Measurable F := hU.comp hρ
  have hG : Measurable G := (measurable_canonicalScaledPairedGaussianShare n).comp
    ((hr.comp measurable_fst).prodMk measurable_snd)
  have hFibre : ∀ᵐ x ∂μ, ν.map (fun V : B ↦ F (x, V)) = κ.map (fun z : C ↦ G (x, z)) := by
    filter_upwards [hSupport] with x hx
    obtain ⟨a, a', ha, ha', hrEq, hRead⟩ :=
      exists_selectedScaledPairedCoordinateShare_unitaryReadout left left' s t hsInv htInv b hbInv i hx
    let b₀ := b x
    have hProxy : (fun V : B ↦ F (x, V)) = scaledUnitaryCoordinateSharePair n a a' i ∘ Function.eval b₀ :=
      funext hRead
    have hEval := measurePreserving_eval (fun _ : Fin L ↦ complexUnitaryHaar (Fin (n + 2))) b₀
    rw [hProxy, ← Measure.map_map (measurable_scaledUnitaryCoordinateSharePair n a a' i) hEval.measurable,
      show ν.map (Function.eval b₀) = complexUnitaryHaar (Fin (n + 2)) from hEval.map_eq,
      map_scaledUnitaryCoordinateSharePair_eq_canonical n ha ha' i]
    change κ.map (canonicalScaledPairedGaussianShare n _) = κ.map (canonicalScaledPairedGaussianShare n (r x))
    rw [← hrEq]
  apply ProbabilityMeasure.toMeasure_injective
  change μ.map (fun x ↦ (g x, U x)) = ((μ.map (fun x ↦ (g x, r x))).prod κ).map (canonicalPairedShareWithGeometry n)
  calc
    _ = ((μ.prod ν).map ρ).map (fun x ↦ (g x, U x)) := by rw [hρMap]
    _ = (μ.prod ν).map (fun p : A × B ↦ (g p.1, F p)) := by
      rw [Measure.map_map (hg.prodMk hU) hρ]
      congr 1
      funext p
      exact Prod.ext (hgInv p.2 p.1) rfl
    _ = (μ.prod κ).map (fun p : A × C ↦ (g p.1, G p)) := map_prod_of_matching_fibre_laws μ ν κ hg hF hG hFibre
    _ = _ := by
      have hMap : Measurable (fun x ↦ (g x, r x)) := hg.prodMk hr
      have hProd : (μ.map (fun x ↦ (g x, r x))).prod κ = (μ.prod κ).map (Prod.map (fun x ↦ (g x, r x)) id) := by
        rw [← Measure.map_prod_map μ κ hMap measurable_id, Measure.map_id]
      rw [hProd, Measure.map_map (measurable_canonicalPairedShareWithGeometry n) (hMap.prodMap measurable_id)]
      rfl

end NHBandPoisson
