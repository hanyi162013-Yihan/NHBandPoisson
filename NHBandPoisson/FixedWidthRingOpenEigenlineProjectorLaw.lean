module

public import NHBandPoisson.FixedWidthSharedBlockProjectorLaw

/-! The exact finite-width normalized projector law for either matrix
view, including bandwidth one. -/

@[expose] public section

noncomputable section

open Function MeasureTheory TopologicalSpace
open scoped Matrix

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {k W : ℕ}

abbrev FixedWidthProjectorState (W k : ℕ) := (Fin k → Fin k) × (Fin k → Fin W → ℂ)

variable {X : Type*} [MeasurableSpace X]

def fixedWidthProjectorReadout (p : (X × FixedWidthProjectorState W k) × (Fin k → ComplexUnitary (Fin W))) :
    X × (Fin W × Fin W → Fin k → ℂ) :=
  (p.1.1, fixedWidthHaarProjectorRows p.1.2.1 p.1.2.2 p.2)

set_option maxHeartbeats 3000000 in
theorem measurable_fixedWidthProjectorReadout :
    Measurable (fixedWidthProjectorReadout (W := W) (k := k) (X := X)) :=
  (measurable_fst.comp measurable_fst).prodMk
    (continuous_fixedWidthHaarProjectorRows.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

def fixedWidthEigenlineProjectorWithGeometryLaw (Q : ProbabilityMeasure (X × FixedWidthProjectorState W k)) :
    ProbabilityMeasure (X × (Fin W × Fin W → Fin k → ℂ)) :=
  observationLaw ((Q : Measure (X × FixedWidthProjectorState W k)).prod
    (Measure.pi (fun _ : Fin k ↦ complexUnitaryHaar (Fin W)))) measurable_fixedWidthProjectorReadout

section ActualMatrix

variable {n L : ℕ}
local notation "Wd" => (n + 1)
local notation "A" => BandMatrix Wd L
local notation "Index" => Fin (Fintype.card (Site Wd L))
local notation "H" => BlockUnitaryFamily Wd L
local notation "D" => Fin k → Fin Wd → ℂ

def fixedWidthRingOpenEigenlineDirections (ordinaryOpen left : Fin k → Bool)
    (s : Fin k → A → Index) (b : Fin k → A → Fin L) (x : A) : D :=
  fun j ↦
    let y := cutPairView x (ordinaryOpen j)
    normalizedBlockProjectorDirection (b j x) (indexedOrientedEigenpair (left j) (s j y) y).2

def fixedWidthRingOpenEigenlineProjectorRows (ordinaryOpen left : Fin k → Bool)
    (s : Fin k → A → Index) (b : Fin k → A → Fin L) (x : A) : Fin Wd × Fin Wd → Fin k → ℂ :=
  fun rs j ↦
    let y := cutPairView x (ordinaryOpen j)
    ((Wd : ℕ) : ℂ) * blockNormalizedEigenlineProjector (indexedOrientedEigenpair (left j) (s j y) y).2
      (b j x) rs.1 rs.2

theorem measurable_fixedWidthRingOpenEigenlineDirections (ordinaryOpen left : Fin k → Bool)
    {s : Fin k → A → Index} (hs : ∀ j, Measurable (s j)) {b : Fin k → A → Fin L} (hb : ∀ j, Measurable (b j)) :
    Measurable (fixedWidthRingOpenEigenlineDirections ordinaryOpen left s b) := by
  apply measurable_pi_iff.mpr
  intro j
  apply measurable_selectedReadout (f := fun b₀ x ↦
    normalizedBlockProjectorDirection b₀
      (indexedOrientedEigenpair (left j) (s j (cutPairView x (ordinaryOpen j))) (cutPairView x (ordinaryOpen j))).2)
    (hb j)
  intro b₀
  exact (measurable_normalizedBlockProjectorDirection b₀).comp (measurable_snd.comp
    ((measurable_selectedReadout (hs j) (measurable_indexedOrientedEigenpair (left j))).comp
      (measurable_cutPairView Wd L (ordinaryOpen j))))

theorem measurable_fixedWidthRingOpenEigenlineProjectorRows (ordinaryOpen left : Fin k → Bool)
    {s : Fin k → A → Index} (hs : ∀ j, Measurable (s j)) {b : Fin k → A → Fin L} (hb : ∀ j, Measurable (b j)) :
    Measurable (fixedWidthRingOpenEigenlineProjectorRows ordinaryOpen left s b) := by
  apply measurable_pi_iff.mpr
  intro rs
  apply measurable_pi_iff.mpr
  intro j
  apply measurable_const.mul
  apply measurable_selectedReadout (f := fun b₀ x ↦
    blockNormalizedEigenlineProjector
      (indexedOrientedEigenpair (left j) (s j (cutPairView x (ordinaryOpen j))) (cutPairView x (ordinaryOpen j))).2
      b₀ rs.1 rs.2) (hb j)
  intro b₀
  exact ((measurable_pi_apply rs.2).comp ((measurable_pi_apply rs.1).comp
    (measurable_blockNormalizedEigenlineProjector b₀))).comp (measurable_snd.comp
      ((measurable_selectedReadout (hs j) (measurable_indexedOrientedEigenpair (left j))).comp
        (measurable_cutPairView Wd L (ordinaryOpen j))))

theorem directionLengthSq_fixedWidthRingOpenEigenlineDirections_eq_one (ordinaryOpen left : Fin k → Bool)
    (s : Fin k → A → Index) (b : Fin k → A → Fin L) {x : A}
    (hx : ∀ view, HasPositiveOrientedBlockRepresentatives (cutPairView x view)) (j : Fin k) :
    directionLengthSq (fixedWidthRingOpenEigenlineDirections ordinaryOpen left s b x j) = 1 := by
  let y := cutPairView x (ordinaryOpen j)
  obtain ⟨v, hv, hMass⟩ := hx (ordinaryOpen j) (left j) (s j y)
  obtain ⟨e, he, hDir⟩ := normalizedBlockProjectorDirection_lineProjector (b j x) (hMass (b j x))
  have hV : (fun r ↦ v (b j x, r)) ≠ 0 :=
    fun h ↦ (hMass (b j x)).ne' ((directionLengthSq_eq_zero_iff _).mpr h)
  change directionLengthSq (normalizedBlockProjectorDirection (b j x)
    (indexedOrientedEigenpair (left j) (s j y) y).2) = 1
  rw [hv, hDir, directionLengthSq_smul, he, directionLengthSq_normalizedGaussianDirection hV, one_pow, one_mul]

set_option maxHeartbeats 6000000 in
theorem fixedWidthRingOpenEigenlineProjectorRows_unitaryBlockConjugation
    (ordinaryOpen left : Fin k → Bool) (s : Fin k → A → Index)
    (hsInv : ∀ j U x, s j (unitaryBlockConjugation U x) = s j x)
    (b : Fin k → A → Fin L) (hbInv : ∀ j U x, b j (unitaryBlockConjugation U x) = b j x)
    {x : A} (hx : ∀ view, HasPositiveOrientedBlockRepresentatives (cutPairView x view)) (U : H) :
    fixedWidthRingOpenEigenlineProjectorRows ordinaryOpen left s b (unitaryBlockConjugation U x) =
      fixedWidthHaarProjectorRows (fun j ↦ b j x) (fixedWidthRingOpenEigenlineDirections ordinaryOpen left s b x) U := by
  funext rs j
  let y := cutPairView x (ordinaryOpen j)
  obtain ⟨v, hv, hMass⟩ := hx (ordinaryOpen j) (left j) (s j y)
  let z := (indexedOrientedEigenpair (left j) (s j y) y).1
  have hP : indexedOrientedEigenpair (left j) (s j y) y = (z, lineProjector v) := Prod.ext rfl hv
  obtain ⟨phase, hPhase, hDir⟩ := normalizedBlockProjectorDirection_lineProjector (b j x) (hMass (b j x))
  simp only [fixedWidthRingOpenEigenlineProjectorRows, hbInv, cutPairView_unitaryBlockConjugation,
    hsInv, indexedOrientedEigenpair_unitaryBlockConjugation, fixedWidthHaarProjectorRows,
    fixedWidthRotatedProjectorRows, fixedWidthRingOpenEigenlineDirections, comp_apply]
  change _ = ((Wd : ℕ) : ℂ) * complexDirectionProjector ((U (b j x)).val *ᵥ
    normalizedBlockProjectorDirection (b j x) (indexedOrientedEigenpair (left j) (s j y) y).2) rs.1 rs.2
  rw [hP, blockNormalizedEigenlineProjector_unitaryBlockMark_lineProjector U z v (b j x) (hMass (b j x)),
    hDir, Matrix.mulVec_smul, complexDirectionProjector_smul_of_unit hPhase]

def fixedWidthRingOpenProjectorState (ordinaryOpen left : Fin k → Bool)
    (s : Fin k → A → Index) (b : Fin k → A → Fin L) (x : A) : FixedWidthProjectorState Wd k :=
  (sharedIndexRepresentative (fun j ↦ b j x), fixedWidthRingOpenEigenlineDirections ordinaryOpen left s b x)

theorem measurable_fixedWidthRingOpenProjectorState (ordinaryOpen left : Fin k → Bool)
    {s : Fin k → A → Index} (hs : ∀ j, Measurable (s j)) {b : Fin k → A → Fin L} (hb : ∀ j, Measurable (b j)) :
    Measurable (fixedWidthRingOpenProjectorState ordinaryOpen left s b) := by
  have hR : Measurable (sharedIndexRepresentative (I := Fin k) (J := Fin L)) := Measurable.of_discrete
  exact (hR.comp (measurable_pi_iff.mpr hb)).prodMk
    (measurable_fixedWidthRingOpenEigenlineDirections ordinaryOpen left hs hb)

set_option maxHeartbeats 13000000 in
theorem observationLaw_fixedWidthRingOpenEigenlineProjectorRows_eq
    (hL : 4 ≤ L) (ordinaryOpen left : Fin k → Bool)
    {s : Fin k → A → Index} (hs : ∀ j, Measurable (s j))
    (hsInv : ∀ j U x, s j (unitaryBlockConjugation U x) = s j x)
    {b : Fin k → A → Fin L} (hb : ∀ j, Measurable (b j))
    (hbInv : ∀ j U x, b j (unitaryBlockConjugation U x) = b j x)
    {g : A → X} (hg : Measurable g) (hgInv : ∀ U x, g (unitaryBlockConjugation U x) = g x) :
    observationLaw (matrixLaw Wd L) (hg.prodMk (measurable_fixedWidthRingOpenEigenlineProjectorRows ordinaryOpen left hs hb)) =
      fixedWidthEigenlineProjectorWithGeometryLaw (observationLaw (matrixLaw Wd L)
        (hg.prodMk (measurable_fixedWidthRingOpenProjectorState ordinaryOpen left hs hb))) := by
  let μ := matrixLaw Wd L
  let ν := blockUnitaryHaar Wd L
  let κ := Measure.pi (fun _ : Fin k ↦ complexUnitaryHaar (Fin Wd))
  let T := fixedWidthRingOpenEigenlineProjectorRows ordinaryOpen left s b
  let R := fixedWidthRingOpenProjectorState ordinaryOpen left s b
  let ρ (p : A × H) := unitaryBlockConjugation p.2 p.1
  let F (p : A × H) := fixedWidthHaarProjectorRows (fun j ↦ b j p.1) (R p.1).2 p.2
  let G (p : A × (Fin k → ComplexUnitary (Fin Wd))) := fixedWidthHaarProjectorRows (R p.1).1 (R p.1).2 p.2
  let S (x : A) := (g x, R x)
  let M := fixedWidthProjectorReadout (W := Wd) (k := k) (X := X)
  have hT : Measurable T := measurable_fixedWidthRingOpenEigenlineProjectorRows ordinaryOpen left hs hb
  have hR : Measurable R := measurable_fixedWidthRingOpenProjectorState ordinaryOpen left hs hb
  have hρ : Measurable ρ := measurable_unitaryBlockConjugation_joint
  have hρMap : (μ.prod ν).map ρ = μ := map_prod_stateEndomorphism_of_invariant μ ν ρ hρ
    (fun U ↦ (measurePreserving_unitaryBlockConjugation U).map_eq)
  have hB : Measurable (fun x : A ↦ fun j ↦ b j x) := measurable_pi_iff.mpr hb
  have hF : Measurable F := continuous_fixedWidthHaarProjectorRows.measurable.comp
    (((hB.prodMk (measurable_snd.comp hR)).comp measurable_fst).prodMk measurable_snd)
  have hG : Measurable G := continuous_fixedWidthHaarProjectorRows.measurable.comp
    ((hR.comp measurable_fst).prodMk measurable_snd)
  have hS : Measurable S := hg.prodMk hR
  have hM : Measurable M := measurable_fixedWidthProjectorReadout
  have hRead : ∀ᵐ p ∂μ.prod ν, T (ρ p) = F p := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hT.comp hρ) hF)).mpr
    filter_upwards [ae_matrixLaw_hasPositiveOrientedBlockRepresentatives_cutPairView (Nat.succ_pos n) hL] with x hx
    exact ae_of_all _ fun U ↦ fixedWidthRingOpenEigenlineProjectorRows_unitaryBlockConjugation
      ordinaryOpen left s hsInv b hbInv hx U
  have hFibre : ∀ᵐ x ∂μ, ν.map (fun U ↦ F (x, U)) = κ.map (fun U ↦ G (x, U)) :=
    ae_of_all _ fun x ↦ map_blockUnitaryHaar_fixedWidthHaarProjectorRows (fun j ↦ b j x) (R x).2
  apply ProbabilityMeasure.toMeasure_injective
  change μ.map (fun x ↦ (g x, T x)) = ((μ.map S).prod κ).map M
  calc
    _ = ((μ.prod ν).map ρ).map (fun x ↦ (g x, T x)) :=
      (congrArg (Measure.map (fun x ↦ (g x, T x))) hρMap).symm
    _ = (μ.prod ν).map (fun p ↦ (g p.1, F p)) := by
      rw [Measure.map_map (hg.prodMk hT) hρ]
      have hEq : (fun x ↦ (g x, T x)) ∘ ρ =ᵐ[μ.prod ν] (fun p ↦ (g p.1, F p)) :=
        hRead.mono fun p h ↦ Prod.ext (hgInv p.2 p.1) h
      exact Measure.map_congr hEq
    _ = (μ.prod κ).map (fun p ↦ (g p.1, G p)) :=
      map_prod_of_matching_fibre_laws μ ν κ hg hF hG hFibre
    _ = _ := by
      rw [← Measure.map_id (μ := κ), Measure.map_prod_map μ κ hS measurable_id,
        Measure.map_map hM (hS.prodMap measurable_id), Measure.map_id]
      rfl

end ActualMatrix

end NHBandPoisson
