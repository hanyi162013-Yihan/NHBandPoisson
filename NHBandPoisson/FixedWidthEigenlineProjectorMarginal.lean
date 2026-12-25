module

public import NHBandPoisson.FixedWidthRingOpenEigenlineProjectorSubsequence

/-! A single fixed-width projector is the width-scaled outer product
of a uniform unit vector, independently of the retained geometry. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory TopologicalSpace
open scoped Topology Matrix

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def sphericalProjectorReadout {W : ℕ} (a : Fin W → ℂ) (rs : Fin W × Fin W) : ℂ :=
  (W : ℂ) * complexDirectionProjector a rs.1 rs.2

theorem continuous_sphericalProjectorReadout {W : ℕ} :
    Continuous (sphericalProjectorReadout (W := W)) :=
  continuous_pi fun rs ↦ continuous_const.mul
    ((continuous_apply rs.1).mul (Complex.continuous_conj.comp (continuous_apply rs.2)))

def sphericalProjectorLaw (W : ℕ) : Measure (Fin W × Fin W → ℂ) :=
  (kernelSphereLaw (Fin W)).map sphericalProjectorReadout

instance isProbabilityMeasure_sphericalProjectorLaw (W : ℕ) :
    IsProbabilityMeasure (sphericalProjectorLaw W) :=
  (Measure.isProbabilityMeasure_map_iff continuous_sphericalProjectorReadout.measurable.aemeasurable).mpr inferInstance

def sphericalProjectorWithGeometryLaw {X : Type*} [MeasurableSpace X] (W : ℕ) (Q : ProbabilityMeasure X) :
    ProbabilityMeasure (X × (Fin W × Fin W → ℂ)) :=
  ⟨(Q : Measure X).prod (sphericalProjectorLaw W), inferInstance⟩

set_option maxHeartbeats 9000000 in
theorem map_fixedWidthEigenlineProjectorWithGeometryLaw_eigenline
    {X : Type*} [MeasurableSpace X] {W k : ℕ} (hW : 0 < W)
    (Q : ProbabilityMeasure (X × FixedWidthProjectorState W k))
    (hQ : ∀ᵐ p ∂(Q : Measure (X × FixedWidthProjectorState W k)), p.2 ∈ fixedWidthUnitProjectorStates W k)
    (j : Fin k) :
    (fixedWidthEigenlineProjectorWithGeometryLaw Q : Measure (X × (Fin W × Fin W → Fin k → ℂ))).map
      (fun p ↦ (p.1, fun rs ↦ p.2 rs j)) =
      (sphericalProjectorWithGeometryLaw W (Q.map Prod.fst) : Measure (X × (Fin W × Fin W → ℂ))) := by
  let : Nonempty (Fin W) := ⟨⟨0, hW⟩⟩
  let A := X × FixedWidthProjectorState W k
  let B := Fin k → ComplexUnitary (Fin W)
  let C := Fin W → ℂ
  let μ : Measure A := Q
  let ν := Measure.pi (fun _ : Fin k ↦ complexUnitaryHaar (Fin W))
  let κ := kernelSphereLaw (Fin W)
  let R := fixedWidthProjectorReadout (X := X) (W := W) (k := k)
  let S (p : X × (Fin W × Fin W → Fin k → ℂ)) := (p.1, fun rs ↦ p.2 rs j)
  let F (p : A × B) := (S (R p)).2
  let T (a : C) := sphericalProjectorReadout a
  have hR : Measurable R := measurable_fixedWidthProjectorReadout
  have hS : Measurable S := measurable_fst.prodMk (measurable_pi_iff.mpr fun rs ↦
    (measurable_pi_apply j).comp ((measurable_pi_apply rs).comp measurable_snd))
  have hF : Measurable F := measurable_snd.comp (hS.comp hR)
  have hT : Measurable T := continuous_sphericalProjectorReadout.measurable
  have hFibre : ∀ᵐ q ∂μ, ν.map (fun u ↦ F (q, u)) = κ.map T := by
    filter_upwards [hQ] with q hq
    let H (U : ComplexUnitary (Fin W)) := U.val *ᵥ q.2.2 j
    have hH : Measurable H := (continuous_subtype_val.matrix_mulVec continuous_const).measurable
    have hEval := measurePreserving_eval
      (μ := fun _ : Fin k ↦ complexUnitaryHaar (Fin W)) (q.2.1 j)
    change ν.map ((T ∘ H) ∘ (fun u : B ↦ u (q.2.1 j))) = _
    rw [← Measure.map_map (hT.comp hH) hEval.measurable]
    change ((ν.map (fun u : B ↦ u (q.2.1 j))).map (T ∘ H)) = _
    rw [hEval.map_eq, ← Measure.map_map hT hH]
    exact congrArg (Measure.map T) (map_complexUnitaryHaar_mulVec_eq_kernelSphereLaw (hq j))
  change ((μ.prod ν).map R).map S = (μ.map Prod.fst).prod (κ.map T)
  rw [Measure.map_map hS hR]
  change (μ.prod ν).map (fun p ↦ (p.1.1, F p)) = _
  rw [map_prod_of_matching_fibre_laws μ ν κ measurable_fst hF (hT.comp measurable_snd) hFibre]
  change (μ.prod κ).map (Prod.map Prod.fst T) = _
  exact (Measure.map_prod_map μ κ measurable_fst hT).symm

set_option maxHeartbeats 7200000 in
theorem observationLaw_fixedWidthRingOpenEigenlineProjector_eigenline
    {X : Type*} [MeasurableSpace X] {d L k : ℕ} (hL : 4 ≤ L) (ordinaryOpen left : Fin k → Bool)
    {s : Fin k → BandMatrix (d + 1) L → Fin (Fintype.card (Site (d + 1) L))}
    (hs : ∀ j, Measurable (s j)) (hsInv : ∀ j U x, s j (unitaryBlockConjugation U x) = s j x)
    {b : Fin k → BandMatrix (d + 1) L → Fin L} (hb : ∀ j, Measurable (b j))
    (hbInv : ∀ j U x, b j (unitaryBlockConjugation U x) = b j x)
    {g : BandMatrix (d + 1) L → X} (hg : Measurable g) (hgInv : ∀ U x, g (unitaryBlockConjugation U x) = g x)
    (j : Fin k) :
    (observationLaw (matrixLaw (d + 1) L)
      (hg.prodMk (measurable_fixedWidthRingOpenEigenlineProjectorRows ordinaryOpen left hs hb))).map
      (fun p ↦ (p.1, fun rs ↦ p.2 rs j)) =
      sphericalProjectorWithGeometryLaw (d + 1) (observationLaw (matrixLaw (d + 1) L) hg) := by
  let A := BandMatrix (d + 1) L
  let Y := X × FixedWidthProjectorState (d + 1) k
  let μ := matrixLaw (d + 1) L
  let hD := hg.prodMk (measurable_fixedWidthRingOpenProjectorState ordinaryOpen left hs hb)
  let Q := observationLaw μ hD
  have hQ : ∀ᵐ p ∂(Q : Measure Y), p.2 ∈ fixedWidthUnitProjectorStates (d + 1) k := by
    have hK := (isCompact_fixedWidthUnitProjectorStates (W := d + 1) (k := k)).isClosed.measurableSet
    apply (ae_map_iff hD.aemeasurable (measurable_snd hK)).mpr
    filter_upwards [ae_matrixLaw_hasPositiveOrientedBlockRepresentatives_cutPairView (Nat.succ_pos d) hL]
      with x hx j
    exact directionLengthSq_fixedWidthRingOpenEigenlineDirections_eq_one ordinaryOpen left s b hx j
  have hFirst : Q.map Prod.fst = observationLaw μ hg :=
    ProbabilityMeasure.toMeasure_injective (Measure.map_map measurable_fst hD)
  rw [observationLaw_fixedWidthRingOpenEigenlineProjectorRows_eq hL ordinaryOpen left hs hsInv hb hbInv hg hgInv]
  apply ProbabilityMeasure.toMeasure_injective
  exact (map_fixedWidthEigenlineProjectorWithGeometryLaw_eigenline (Nat.succ_pos d) Q hQ j).trans
    (congrArg (fun P : ProbabilityMeasure X ↦
      (sphericalProjectorWithGeometryLaw (d + 1) P : Measure (X × (Fin (d + 1) × Fin (d + 1) → ℂ)))) hFirst)

theorem continuous_sphericalProjectorWithGeometryLaw
    {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (W : ℕ) :
    Continuous (sphericalProjectorWithGeometryLaw (X := X) W) := by
  let P : ProbabilityMeasure (Fin W × Fin W → ℂ) := ⟨sphericalProjectorLaw W, inferInstance⟩
  change Continuous (fun Q : ProbabilityMeasure X ↦ Q.prod P)
  exact ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_const)

set_option maxHeartbeats 6500000 in
theorem tendsto_fixedWidthRingOpenEigenlineProjector_eigenline
    {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {d k : ℕ} (L : ℕ → ℕ) (hL : ∀ n, 4 ≤ L n)
    (ordinaryOpen left : Fin k → Bool)
    {s : ∀ n, Fin k → BandMatrix (d + 1) (L n) → Fin (Fintype.card (Site (d + 1) (L n)))}
    (hs : ∀ n j, Measurable (s n j)) (hsInv : ∀ n j U x, s n j (unitaryBlockConjugation U x) = s n j x)
    {b : ∀ n, Fin k → BandMatrix (d + 1) (L n) → Fin (L n)} (hb : ∀ n j, Measurable (b n j))
    (hbInv : ∀ n j U x, b n j (unitaryBlockConjugation U x) = b n j x)
    {g : ∀ n, BandMatrix (d + 1) (L n) → X} (hg : ∀ n, Measurable (g n))
    (hgInv : ∀ n U x, g n (unitaryBlockConjugation U x) = g n x)
    {Q : ProbabilityMeasure X}
    (hGeom : Tendsto (fun n ↦ observationLaw (matrixLaw (d + 1) (L n)) (hg n)) atTop (𝓝 Q))
    (j : Fin k) :
    Tendsto (fun n ↦ (observationLaw (matrixLaw (d + 1) (L n))
      ((hg n).prodMk (measurable_fixedWidthRingOpenEigenlineProjectorRows ordinaryOpen left (hs n) (hb n)))).map
        (fun p ↦ (p.1, fun rs ↦ p.2 rs j)))
      atTop (𝓝 (sphericalProjectorWithGeometryLaw (d + 1) Q)) := by
  have h := (continuous_sphericalProjectorWithGeometryLaw (X := X) (d + 1)).continuousAt.tendsto.comp hGeom
  exact h.congr fun n ↦ (observationLaw_fixedWidthRingOpenEigenlineProjector_eigenline
    (hL n) ordinaryOpen left (hs n) (hsInv n) (hb n) (hbInv n) (hg n) (hgInv n) j).symm

end NHBandPoisson
