module

public import NHBandPoisson.DistinctBlockPairedShareKernel
public import NHBandPoisson.ExceptionalFibreObservationVariation

/-! For matrix-selected pairs in a family of distinct blocks,
the exact product of overlap kernels also holds jointly with invariant geometry. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I]
variable {n L : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

local notation "A" => BandMatrix (n + 2) L
local notation "Index" => Fin (Fintype.card (Site (n + 2) L))

def selectedBlockCollisionEvent (b : I → A → Fin L) : Set A :=
  {x | ¬ Injective (fun j ↦ b j x)}

theorem measurableSet_selectedBlockCollisionEvent {b : I → A → Fin L} (hb : ∀ j, Measurable (b j)) :
    MeasurableSet (selectedBlockCollisionEvent b) :=
  (Measurable.of_eval hb) (MeasurableSet.of_discrete : MeasurableSet {f : I → Fin L | ¬ Injective f})

set_option maxHeartbeats 3900000 in
theorem abs_measureReal_selectedScaledPairedCoordinateShareFamily_sub_overlap_kernel_le
    (μ : Measure A) [IsProbabilityMeasure μ]
    (hμ : ∀ U : BlockUnitaryFamily (n + 2) L, μ.map (unitaryBlockConjugation U) = μ)
    (hSupport : ∀ᵐ x ∂μ, HasPositiveOrientedBlockRepresentatives x)
    (left left' : I → Bool) {s t : I → A → Index}
    (hs : ∀ j, Measurable (s j)) (ht : ∀ j, Measurable (t j))
    (hsInv : ∀ j U x, s j (unitaryBlockConjugation U x) = s j x)
    (htInv : ∀ j U x, t j (unitaryBlockConjugation U x) = t j x)
    {g : A → X} (hg : Measurable g) (hgInv : ∀ U x, g (unitaryBlockConjugation U x) = g x)
    {b : I → A → Fin L} (hb : ∀ j, Measurable (b j))
    (hbInv : ∀ j U x, b j (unitaryBlockConjugation U x) = b j x)
    (i : I → Fin (n + 2)) (D : Set (X × (I → ℝ × ℝ))) :
    |(observationLaw μ (hg.prodMk (Measurable.of_eval fun j ↦
      measurable_selectedScaledPairedCoordinateShare (left j) (left' j) (hs j) (ht j) (hb j) (i j))) :
        Measure (X × (I → ℝ × ℝ))).real D -
      (finitePairedShareFamilyWithGeometryLaw n (observationLaw μ (hg.prodMk (Measurable.of_eval fun j ↦
        measurable_selectedPairedBlockOverlap (left j) (left' j) (hs j) (ht j) (hb j)))) :
          Measure (X × (I → ℝ × ℝ))).real D| ≤ μ.real (selectedBlockCollisionEvent b) := by
  classical
  let B := BlockUnitaryFamily (n + 2) L
  let C := I → Fin (n + 2) → ℂ
  let ν := blockUnitaryHaar (n + 2) L
  let κ := Measure.pi (fun _ : I ↦ Measure.pi (fun _ : Fin (n + 2) ↦ circularGaussian (1 / 2)))
  let ρ (p : A × B) := unitaryBlockConjugation p.2 p.1
  let U (x : A) j := selectedScaledPairedCoordinateShare (left j) (left' j) (s j) (t j) (b j) (i j) x
  let r (x : A) j := selectedPairedBlockOverlap (left j) (left' j) (s j) (t j) (b j) x
  let F (p : A × B) := U (ρ p)
  let G (p : A × C) j := canonicalScaledPairedGaussianShare n (r p.1 j) (p.2 j)
  have hρ : Measurable ρ := measurable_unitaryBlockConjugation_joint
  have hρMap : (μ.prod ν).map ρ = μ := map_prod_stateEndomorphism_of_invariant μ ν ρ hρ hμ
  have hU : Measurable U := Measurable.of_eval fun j ↦
    measurable_selectedScaledPairedCoordinateShare (left j) (left' j) (hs j) (ht j) (hb j) (i j)
  have hr : Measurable r := Measurable.of_eval fun j ↦
    measurable_selectedPairedBlockOverlap (left j) (left' j) (hs j) (ht j) (hb j)
  have hF : Measurable F := hU.comp hρ
  have hG : Measurable G := by
    apply Measurable.of_eval
    intro j
    have hj : Measurable (fun p : A × C ↦ (r p.1 j, p.2 j)) :=
      ((measurable_pi_apply j).comp (hr.comp measurable_fst)).prodMk ((measurable_pi_apply j).comp measurable_snd)
    exact (measurable_canonicalScaledPairedGaussianShare n).comp hj
  have hFibre : ∀ᵐ x ∂μ, x ∉ selectedBlockCollisionEvent b →
      ν.map (fun V : B ↦ F (x, V)) = κ.map (fun z : C ↦ G (x, z)) := by
    filter_upwards [hSupport] with x hx hxGood
    have hbDistinct : Injective (fun j ↦ b j x) := not_not.mp hxGood
    choose v w hv hw hrOverlap hRead using fun j ↦
      exists_selectedScaledPairedCoordinateShare_unitaryReadout (left j) (left' j) (s j) (t j)
        (hsInv j) (htInv j) (b j) (hbInv j) (i j) hx
    have hProxy : (fun V : B ↦ F (x, V)) =
        fun V j ↦ scaledUnitaryCoordinateSharePair n (v j) (w j) (i j) (V (b j x)) := by
      funext V j
      exact hRead j V
    rw [hProxy, map_blockUnitaryHaar_scaledCoordinateSharePairFamily hbDistinct i hv hw]
    congr 1
    funext z j
    change canonicalScaledPairedGaussianShare n _ (z j) = canonicalScaledPairedGaussianShare n (r x j) (z j)
    rw [← hrOverlap j]
  have hLeft : μ.map (fun x ↦ (g x, U x)) = (μ.prod ν).map (fun p : A × B ↦ (g p.1, F p)) := by
    calc
      _ = ((μ.prod ν).map ρ).map (fun x ↦ (g x, U x)) := by rw [hρMap]
      _ = _ := by
        rw [Measure.map_map (hg.prodMk hU) hρ]
        congr 1
        funext p
        exact Prod.ext (hgInv p.2 p.1) rfl
  have hRight : ((μ.map (fun x ↦ (g x, r x))).prod κ).map (canonicalPairedFamilyWithGeometry n) =
      (μ.prod κ).map (fun p : A × C ↦ (g p.1, G p)) := by
    have hMap : Measurable (fun x ↦ (g x, r x)) := hg.prodMk hr
    have hProd : (μ.map (fun x ↦ (g x, r x))).prod κ = (μ.prod κ).map (Prod.map (fun x ↦ (g x, r x)) id) := by
      rw [← Measure.map_prod_map μ κ hMap measurable_id, Measure.map_id]
    rw [hProd, Measure.map_map (measurable_canonicalPairedFamilyWithGeometry n) (hMap.prodMap measurable_id)]
    rfl
  change |(μ.map (fun x ↦ (g x, U x))).real D -
    (((μ.map (fun x ↦ (g x, r x))).prod κ).map (canonicalPairedFamilyWithGeometry n)).real D| ≤ _
  rw [hLeft, hRight]
  exact abs_measureReal_prod_map_sub_le_of_matching_fibre_laws_off μ ν κ hg hF hG
    (measurableSet_selectedBlockCollisionEvent hb) hFibre D

set_option maxHeartbeats 3900000 in
theorem observationLaw_selectedScaledPairedCoordinateShareFamily_eq_overlap_kernel
    (μ : Measure A) [IsProbabilityMeasure μ]
    (hμ : ∀ U : BlockUnitaryFamily (n + 2) L, μ.map (unitaryBlockConjugation U) = μ)
    (hSupport : ∀ᵐ x ∂μ, HasPositiveOrientedBlockRepresentatives x)
    (left left' : I → Bool) {s t : I → A → Index}
    (hs : ∀ j, Measurable (s j)) (ht : ∀ j, Measurable (t j))
    (hsInv : ∀ j U x, s j (unitaryBlockConjugation U x) = s j x)
    (htInv : ∀ j U x, t j (unitaryBlockConjugation U x) = t j x)
    {g : A → X} (hg : Measurable g) (hgInv : ∀ U x, g (unitaryBlockConjugation U x) = g x)
    {b : I → A → Fin L} (hb : ∀ j, Measurable (b j))
    (hbInv : ∀ j U x, b j (unitaryBlockConjugation U x) = b j x)
    (hDistinct : ∀ᵐ x ∂μ, Injective (fun j ↦ b j x)) (i : I → Fin (n + 2)) :
    observationLaw μ (hg.prodMk (Measurable.of_eval fun j ↦
      measurable_selectedScaledPairedCoordinateShare (left j) (left' j) (hs j) (ht j) (hb j) (i j))) =
      finitePairedShareFamilyWithGeometryLaw n (observationLaw μ (hg.prodMk (Measurable.of_eval fun j ↦
        measurable_selectedPairedBlockOverlap (left j) (left' j) (hs j) (ht j) (hb j)))) := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro D _
  have hE : μ (selectedBlockCollisionEvent b) = 0 := ae_iff.mp hDistinct
  have h := abs_measureReal_selectedScaledPairedCoordinateShareFamily_sub_overlap_kernel_le
    μ hμ hSupport left left' hs ht hsInv htInv hg hgInv hb hbInv i D
  rw [show μ.real (selectedBlockCollisionEvent b) = 0 from by simp only [Measure.real, hE, ENNReal.toReal_zero]] at h
  have hEq := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hEq

end NHBandPoisson
