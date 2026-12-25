module

public import NHBandPoisson.EigenlineBlockDirectionLaw
public import NHBandPoisson.PeriodicRankFamilyAnchorLaw

/-! A block-unitary change of basis preserves radial spectral ranks
and the full oriented family of sampled maximizing blocks. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Function
open scoped ENNReal Matrix

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {W L : ℕ}

local notation "Index" => Fin (Fintype.card (Site W L))

def unitaryBlockConjugation (U : Fin L → ComplexUnitary (Fin W)) (A : BandMatrix W L) : BandMatrix W L :=
  (unitaryBlockMark U (0, A)).2

theorem measurable_unitaryBlockConjugation_joint :
    Measurable (fun p : BandMatrix W L × (Fin L → ComplexUnitary (Fin W)) ↦ unitaryBlockConjugation p.2 p.1) :=
  measurable_snd.comp (measurable_unitaryBlockMark.comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))

theorem measurePreserving_unitaryBlockConjugation (U : Fin L → ComplexUnitary (Fin W)) :
    MeasurePreserving (unitaryBlockConjugation U) (matrixLaw W L) (matrixLaw W L) := by
  let V (b : Fin L) := (U b).val
  let D := diagonalBlockMatrix V
  change MeasurePreserving (fun A : BandMatrix W L ↦ D * A * Dᴴ) (matrixLaw W L) (matrixLaw W L)
  exact ⟨((continuous_const.mul continuous_id).mul continuous_const).measurable,
    matrixLaw_map_diagonalBlock_conjugation V (fun b ↦ complexUnitary_mul_conjTranspose (U b))⟩

theorem charpoly_unitaryBlockConjugation (U : Fin L → ComplexUnitary (Fin W)) (A : BandMatrix W L) :
    (unitaryBlockConjugation U A).charpoly = A.charpoly :=
  charpoly_unitary_conjugation _ A (diagonalBlockMatrix_conjTranspose_mul _
    (fun b ↦ complexUnitary_conjTranspose_mul (U b)))

theorem adjoint_unitaryBlockConjugation (U : Fin L → ComplexUnitary (Fin W)) (A : BandMatrix W L) :
    (unitaryBlockConjugation U A)ᴴ = unitaryBlockConjugation U Aᴴ := by
  let D := diagonalBlockMatrix (fun b ↦ (U b).val)
  change (D * A * Dᴴ)ᴴ = D * Aᴴ * Dᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

def indexedOrientedEigenpair (left : Bool) (j : Index) (A : BandMatrix W L) : EigenpairMark W L :=
  if left then indexedLeftEigenpair j A else indexedRightEigenpair j A

theorem measurable_indexedOrientedEigenpair (left : Bool) (j : Index) :
    Measurable (indexedOrientedEigenpair left j) := by
  cases left
  · exact measurable_indexedRightEigenpair j
  · exact measurable_indexedLeftEigenpair j

theorem indexedOrientedEigenpair_unitaryBlockConjugation
    (left : Bool) (j : Index) (U : Fin L → ComplexUnitary (Fin W)) (A : BandMatrix W L) :
    indexedOrientedEigenpair left j (unitaryBlockConjugation U A) = unitaryBlockMark U (indexedOrientedEigenpair left j A) := by
  have h (B : BandMatrix W L) : indexedRightEigenpair j (unitaryBlockConjugation U B) =
      unitaryBlockMark U (indexedRightEigenpair j B) :=
    indexedRightEigenpair_diagonalBlock_conjugation (fun b ↦ (U b).val)
      (fun b ↦ complexUnitary_conjTranspose_mul (U b)) j B
  cases left
  · exact h A
  · change conjugateSpectralMark (indexedRightEigenpair j (unitaryBlockConjugation U A)ᴴ) =
      unitaryBlockMark U (conjugateSpectralMark (indexedRightEigenpair j Aᴴ))
    rw [adjoint_unitaryBlockConjugation, h]
    rfl

theorem orderedRightLine_blockMass_unitaryBlockConjugation
    (U : Fin L → ComplexUnitary (Fin W)) (A : BandMatrix W L) (j : Index) (b : Fin L) :
    markedBlockMass (orderedRightLine (unitaryBlockConjugation U A) j) b =
      markedBlockMass (orderedRightLine A j) b := by
  have h := indexedOrientedEigenpair_unitaryBlockConjugation false j U A
  have hP := congrArg Prod.snd h
  change orderedRightLine (unitaryBlockConjugation U A) j =
    (unitaryBlockMark U (orderedEigenvalues A j, orderedRightLine A j)).2 at hP
  rw [hP]
  by_cases hs : A.charpoly.Separable
  · obtain ⟨v, _, _, hv⟩ := orderedRightLine_spec hs j
    rw [hv]
    have he := congrArg (fun p : ℂ × (Fin L → ℝ) ↦ p.2 b)
      (spectralAndBlockMasses_unitaryBlockMark_lineProjector U (orderedEigenvalues A j) v)
    exact he
  · simp [orderedRightLine, hs, unitaryBlockMark, conjugateEigenpairMark]

theorem orientedLineMaximizerWeight_unitaryBlockConjugation
    (U : Fin L → ComplexUnitary (Fin W)) (A : BandMatrix W L) (left : Bool) (j : Index) (b : Fin L) :
    orientedLineMaximizerWeight left (unitaryBlockConjugation U A) j b =
      orientedLineMaximizerWeight left A j b := by
  have h (B : BandMatrix W L) : orderedLineMaximizerWeight (unitaryBlockConjugation U B) j b =
      orderedLineMaximizerWeight B j b := by
    unfold orderedLineMaximizerWeight
    rw [funext (orderedRightLine_blockMass_unitaryBlockConjugation U B j)]
  cases left
  · exact h A
  · change orderedLineMaximizerWeight (unitaryBlockConjugation U A)ᴴ j b = orderedLineMaximizerWeight Aᴴ j b
    rw [adjoint_unitaryBlockConjugation, h]

theorem periodicLocationPoints_fst_unitaryBlockConjugation
    (left : Bool) (s : ℝ) (z : ℂ) (U : Fin L → ComplexUnitary (Fin W)) (A : BandMatrix W L) (j : Index) :
    (periodicLocationPoints false left s z (unitaryBlockConjugation U A) j).1 =
      (periodicLocationPoints false left s z A j).1 := by
  have h (B : BandMatrix W L) : orderedEigenvalues (unitaryBlockConjugation U B) = orderedEigenvalues B :=
    orderedEigenvalues_eq_of_charpoly_eq (charpoly_unitaryBlockConjugation U B)
  cases left
  · change (s : ℂ) * (orderedEigenvalues (unitaryBlockConjugation U A) j - z) =
      (s : ℂ) * (orderedEigenvalues A j - z)
    rw [h]
  · change (s : ℂ) * (star (orderedEigenvalues (unitaryBlockConjugation U A)ᴴ j) - z) =
      (s : ℂ) * (star (orderedEigenvalues Aᴴ j) - z)
    rw [adjoint_unitaryBlockConjugation, h]

theorem periodicRadialRankLineIndex_unitaryBlockConjugation
    (left : Bool) (s : ℝ) (z : ℂ) (r : Index) (U : Fin L → ComplexUnitary (Fin W)) (A : BandMatrix W L) :
    periodicRadialRankLineIndex left s z r (unitaryBlockConjugation U A) = periodicRadialRankLineIndex left s z r A := by
  unfold periodicRadialRankLineIndex
  simp_rw [periodicLocationPoints_fst_unitaryBlockConjugation]

theorem map_familyLineAnchorLaw_unitaryBlockConjugation {I : Type*} [Fintype I] [NeZero L]
    (U : Fin L → ComplexUnitary (Fin W)) (left : I → Bool) {select : I → BandMatrix W L → Index}
    (hSelect : ∀ i, Measurable (select i))
    (hInv : ∀ i A, select i (unitaryBlockConjugation U A) = select i A) :
    (familyLineAnchorLaw left select).map (Prod.map (unitaryBlockConjugation U) id) = familyLineAnchorLaw left select := by
  let C := unitaryBlockConjugation U
  let F : BandMatrix W L × (I → Fin L) → BandMatrix W L × (I → Fin L) := Prod.map C id
  have hC := measurePreserving_unitaryBlockConjugation U
  have hF : Measurable F := hC.measurable.prodMap measurable_id
  have hWeight (a : I → Fin L) :
      (fun A ↦ familyLineAnchorWeight left select A a) ∘ C = fun A ↦ familyLineAnchorWeight left select A a := by
    funext A
    change (∏ i, orientedLineMaximizerWeight (left i) (unitaryBlockConjugation U A)
      (select i (unitaryBlockConjugation U A)) (a i)) = _
    simp_rw [hInv, orientedLineMaximizerWeight_unitaryBlockConjugation]
    rfl
  have hM (a : I → Fin L) :
      (((matrixLaw W L).withDensity (fun A ↦ familyLineAnchorWeight left select A a)).map
        (fun A ↦ (A, a))).map F =
      ((matrixLaw W L).withDensity (fun A ↦ familyLineAnchorWeight left select A a)).map (fun A ↦ (A, a)) := by
    let J (A : BandMatrix W L) := (A, a)
    have hJ : Measurable J := measurable_id.prodMk measurable_const
    rw [Measure.map_map hF hJ, show F ∘ J = J ∘ C from rfl, ← Measure.map_map hJ hC.measurable]
    nth_rw 1 [← hWeight a]
    rw [map_withDensity_comp_of_measurePreserving hC (measurable_familyLineAnchorWeight left hSelect a)]
  change (familyLineAnchorLaw left select).map F = _
  rw [familyLineAnchorLaw, Measure.map_sum hF.aemeasurable]
  simp_rw [hM]

theorem map_fullOrientedLineAnchorLaw_unitaryBlockConjugation [NeZero L] (U : Fin L → ComplexUnitary (Fin W)) :
    (fullOrientedLineAnchorLaw W L).map (Prod.map (unitaryBlockConjugation U) id) =
      fullOrientedLineAnchorLaw W L :=
  map_familyLineAnchorLaw_unitaryBlockConjugation U _ (fun _ ↦ measurable_const) (fun _ _ ↦ rfl)

end NHBandPoisson
