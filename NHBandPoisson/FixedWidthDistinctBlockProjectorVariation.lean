module

public import NHBandPoisson.FixedWidthEigenlineProjectorMarginal
public import NHBandPoisson.ExceptionalFibreObservationVariation

/-! The fixed-width projector law differs from an independent family
by at most the probability that two selected blocks coincide. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Matrix

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {W k : ℕ}

def sphericalProjectorFamilyLaw (W k : ℕ) : Measure (Fin k → Fin W × Fin W → ℂ) :=
  Measure.pi (fun _ : Fin k ↦ sphericalProjectorLaw W)

instance (W k : ℕ) : IsProbabilityMeasure (sphericalProjectorFamilyLaw W k) := by
  unfold sphericalProjectorFamilyLaw
  infer_instance

def sphericalProjectorFamilyWithGeometryLaw {X : Type*} [MeasurableSpace X]
    (W k : ℕ) (Q : ProbabilityMeasure X) : ProbabilityMeasure (X × (Fin k → Fin W × Fin W → ℂ)) :=
  ⟨(Q : Measure X).prod (sphericalProjectorFamilyLaw W k), inferInstance⟩

set_option maxHeartbeats 7300000 in
theorem map_fixedWidthHaarProjectorRows_flip_of_injective
    (hW : 0 < W) (r : Fin k → Fin k) (hr : Injective r) (a : Fin k → Fin W → ℂ)
    (ha : ∀ j, directionLengthSq (a j) = 1) :
    (Measure.pi (fun _ : Fin k ↦ complexUnitaryHaar (Fin W))).map
      (fun u j rs ↦ fixedWidthHaarProjectorRows r a u rs j) = sphericalProjectorFamilyLaw W k := by
  let : Nonempty (Fin W) := ⟨⟨0, hW⟩⟩
  let U := ComplexUnitary (Fin W)
  let ν := complexUnitaryHaar (Fin W)
  let E (u : Fin k → U) (j : Fin k) := u (r j)
  let F (j : Fin k) (u : U) := sphericalProjectorReadout (u.val *ᵥ a j)
  have hE : Measurable E := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (r j)
  have hEM : (Measure.pi (fun _ : Fin k ↦ ν)).map E = Measure.pi (fun _ : Fin k ↦ ν) := by
    change (Measure.pi (fun _ : Fin k ↦ ν)).map (fun u j ↦ u (r j)) = _
    rw [← Measure.infinitePi_eq_pi, Measure.map_infinitePi_infinitePi_of_inj hr, Measure.infinitePi_eq_pi]
  have hT (j : Fin k) : Measurable (fun u : U ↦ u.val *ᵥ a j) :=
    (continuous_subtype_val.matrix_mulVec continuous_const).measurable
  have hF (j : Fin k) : Measurable (F j) := continuous_sphericalProjectorReadout.measurable.comp (hT j)
  have hFM (j : Fin k) : ν.map (F j) = sphericalProjectorLaw W := by
    change ν.map (sphericalProjectorReadout ∘ (fun u : U ↦ u.val *ᵥ a j)) = _
    rw [← Measure.map_map continuous_sphericalProjectorReadout.measurable (hT j),
      map_complexUnitaryHaar_mulVec_eq_kernelSphereLaw (ha j)]
    rfl
  have hMP : MeasurePreserving (fun u : Fin k → U ↦ fun j ↦ F j (u j))
      (Measure.pi (fun _ : Fin k ↦ ν)) (sphericalProjectorFamilyLaw W k) :=
    measurePreserving_pi _ _ fun j ↦ ⟨hF j, hFM j⟩
  change (Measure.pi (fun _ : Fin k ↦ ν)).map ((fun u j ↦ F j (u j)) ∘ E) = _
  exact (hMP.comp ⟨hE, hEM⟩).map_eq

set_option maxHeartbeats 10500000 in
theorem abs_real_fixedWidthEigenlineProjectorWithGeometryLaw_flip_sub_family
    {X : Type*} [MeasurableSpace X] (hW : 0 < W)
    (Q : ProbabilityMeasure (X × FixedWidthProjectorState W k))
    (hQ : ∀ᵐ p ∂(Q : Measure (X × FixedWidthProjectorState W k)), p.2 ∈ fixedWidthUnitProjectorStates W k)
    (D : Set (X × (Fin k → Fin W × Fin W → ℂ))) :
    |((fixedWidthEigenlineProjectorWithGeometryLaw Q : Measure (X × (Fin W × Fin W → Fin k → ℂ))).map
        (fun p ↦ (p.1, fun j rs ↦ p.2 rs j))).real D -
      (sphericalProjectorFamilyWithGeometryLaw W k (Q.map Prod.fst) :
        Measure (X × (Fin k → Fin W × Fin W → ℂ))).real D| ≤
      (Q : Measure (X × FixedWidthProjectorState W k)).real {p | ¬ Injective p.2.1} := by
  let A := X × FixedWidthProjectorState W k
  let H := Fin k → ComplexUnitary (Fin W)
  let Z := Fin k → Fin W × Fin W → ℂ
  let μ : Measure A := Q
  let ν := Measure.pi (fun _ : Fin k ↦ complexUnitaryHaar (Fin W))
  let κ := sphericalProjectorFamilyLaw W k
  let R := fixedWidthProjectorReadout (W := W) (k := k) (X := X)
  let T (p : X × (Fin W × Fin W → Fin k → ℂ)) := (p.1, fun j rs ↦ p.2 rs j)
  let F (p : A × H) := (T (R p)).2
  let E : Set A := {p | ¬ Injective p.2.1}
  have hR : Measurable R := measurable_fixedWidthProjectorReadout
  have hT : Measurable T := measurable_fst.prodMk (measurable_pi_iff.mpr fun j ↦
    measurable_pi_iff.mpr fun rs ↦ (measurable_pi_apply j).comp ((measurable_pi_apply rs).comp measurable_snd))
  have hF : Measurable F := measurable_snd.comp (hT.comp hR)
  have hE : MeasurableSet E :=
    (measurable_fst.comp measurable_snd) (MeasurableSet.of_discrete (s := {b : Fin k → Fin k | ¬ Injective b}))
  have hMatch : ∀ᵐ p ∂μ, p ∉ E → ν.map (fun u ↦ F (p, u)) = κ.map (id : Z → Z) := by
    filter_upwards [hQ] with p hp hP
    have hp' : Injective p.2.1 := not_not.mp hP
    rw [Measure.map_id]
    exact map_fixedWidthHaarProjectorRows_flip_of_injective hW p.2.1 hp' p.2.2 hp
  have h := abs_measureReal_prod_map_sub_le_of_matching_fibre_laws_off μ ν κ
    measurable_fst hF (measurable_snd : Measurable (Prod.snd : A × Z → Z)) hE hMatch D
  change |(((μ.prod ν).map R).map T).real D - ((μ.map Prod.fst).prod κ).real D| ≤ μ.real E
  rw [Measure.map_map hT hR]
  have hProd : (μ.prod κ).map (Prod.map Prod.fst id) = (μ.map Prod.fst).prod κ := by
    rw [← Measure.map_prod_map μ κ measurable_fst measurable_id, Measure.map_id]
  rw [← hProd]
  exact h

set_option maxHeartbeats 12500000 in
theorem abs_real_fixedWidthRingOpenProjectorFamily_sub_product
    {X : Type*} [MeasurableSpace X] {d L k : ℕ} (hL : 4 ≤ L) (ordinaryOpen left : Fin k → Bool)
    {s : Fin k → BandMatrix (d + 1) L → Fin (Fintype.card (Site (d + 1) L))}
    (hs : ∀ j, Measurable (s j)) (hsInv : ∀ j U x, s j (unitaryBlockConjugation U x) = s j x)
    {b : Fin k → BandMatrix (d + 1) L → Fin L} (hb : ∀ j, Measurable (b j))
    (hbInv : ∀ j U x, b j (unitaryBlockConjugation U x) = b j x)
    {g : BandMatrix (d + 1) L → X} (hg : Measurable g) (hgInv : ∀ U x, g (unitaryBlockConjugation U x) = g x)
    (D : Set (X × (Fin k → Fin (d + 1) × Fin (d + 1) → ℂ))) :
    |(((observationLaw (matrixLaw (d + 1) L)
        (hg.prodMk (measurable_fixedWidthRingOpenEigenlineProjectorRows ordinaryOpen left hs hb))).map
        (fun p ↦ (p.1, fun j rs ↦ p.2 rs j)) :
        ProbabilityMeasure (X × (Fin k → Fin (d + 1) × Fin (d + 1) → ℂ))) : Measure _).real D -
      (sphericalProjectorFamilyWithGeometryLaw (d + 1) k (observationLaw (matrixLaw (d + 1) L) hg) :
        Measure _).real D| ≤
      (matrixLaw (d + 1) L).real {x | ¬ Injective (fun j ↦ b j x)} := by
  let A := BandMatrix (d + 1) L
  let Y := X × FixedWidthProjectorState (d + 1) k
  let μ := matrixLaw (d + 1) L
  let R := fixedWidthRingOpenProjectorState ordinaryOpen left s b
  let hD := hg.prodMk (measurable_fixedWidthRingOpenProjectorState ordinaryOpen left hs hb)
  let Q := observationLaw μ hD
  let E : Set Y := {p | ¬ Injective p.2.1}
  have hQ : ∀ᵐ p ∂(Q : Measure Y), p.2 ∈ fixedWidthUnitProjectorStates (d + 1) k := by
    apply (ae_map_iff hD.aemeasurable
      (measurable_snd (isCompact_fixedWidthUnitProjectorStates.isClosed.measurableSet))).mpr
    filter_upwards [ae_matrixLaw_hasPositiveOrientedBlockRepresentatives_cutPairView (Nat.succ_pos d) hL]
      with x hx j
    exact directionLengthSq_fixedWidthRingOpenEigenlineDirections_eq_one ordinaryOpen left s b hx j
  have hFirst : Q.map Prod.fst = observationLaw μ hg :=
    ProbabilityMeasure.toMeasure_injective (Measure.map_map measurable_fst hD)
  have hE : MeasurableSet E :=
    (measurable_fst.comp measurable_snd) (MeasurableSet.of_discrete (s := {b : Fin k → Fin k | ¬ Injective b}))
  have hEq : (Q : Measure Y).real E = μ.real {x | ¬ Injective (fun j ↦ b j x)} := by
    change (μ.map (fun x : A ↦ (g x, R x))).real E = _
    rw [map_measureReal_apply hD hE]
    congr 1
    ext x
    change (¬ Injective (sharedIndexRepresentative (fun j ↦ b j x))) ↔ (¬ Injective (fun j ↦ b j x))
    have hI : Injective (sharedIndexRepresentative (fun j ↦ b j x)) ↔ Injective (fun j ↦ b j x) := by
      constructor
      · exact fun h _ _ he ↦ h ((sharedIndexRepresentative_apply_eq_iff _ _ _).mpr he)
      · exact fun h _ _ he ↦ h ((sharedIndexRepresentative_apply_eq_iff _ _ _).mp he)
    exact not_congr hI
  rw [observationLaw_fixedWidthRingOpenEigenlineProjectorRows_eq hL ordinaryOpen left hs hsInv hb hbInv hg hgInv]
  have h := abs_real_fixedWidthEigenlineProjectorWithGeometryLaw_flip_sub_family (Nat.succ_pos d) Q hQ D
  change _ ≤ (Q : Measure Y).real E at h
  rw [hFirst, hEq] at h
  exact h

end NHBandPoisson
