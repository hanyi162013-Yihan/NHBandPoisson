module

public import NHBandPoisson.SchurFlagHaarChart
public import NHBandPoisson.SchurFlagUpperConjugation

/-! The spectral coordinates of a Schur flag are the diagonal and the
strictly upper entries, with product complex Lebesgue measure. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped Matrix.Norms.Elementwise ENNReal BigOperators

namespace NHBandPoisson

variable {k m : ℕ}
local notation "E" => SchurFlagChartCoordinates k m
local notation "F" => SchurFlagFrameCoords k m
local notation "Z" => Fin k → ℂ
local notation "T" => FlagLowerEntry k → ℂ

def schurFlagUpperEntrySplit (k : ℕ) : Fin k ⊕ FlagLowerEntry k ≃ FlagUpperEntry k where
  toFun := Sum.elim (fun j ↦ ⟨j,j,le_rfl⟩) (fun p ↦ ⟨p.2.val,p.1,p.2.property.le⟩)
  invFun p := if h : p.2.val = p.1 then .inl p.1 else .inr ⟨p.2.val,p.1,lt_of_le_of_ne p.2.property h⟩
  left_inv := by
    rintro (j|p)
    · simp
    · have h := ne_of_lt p.2.property
      simp [h]
  right_inv := by
    rintro ⟨j,i,hi⟩
    by_cases h : i = j
    · subst i
      simp
    · simp [h]

def schurFlagSpectralCoordinateSplit (k m : ℕ) :
    SchurFlagChartCoordinates k m ≃ᵐ SchurFlagFrameCoords k m × ((Fin k → ℂ) × (FlagLowerEntry k → ℂ)) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : SchurFlagChartIndex k m ↦ ℂ)).trans
    ((MeasurableEquiv.refl _).prodCongr
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin k ⊕ FlagLowerEntry k ↦ ℂ)
        (schurFlagUpperEntrySplit k).symm).trans
          (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ FlagLowerEntry k ↦ ℂ))))

theorem volume_preserving_schurFlagSpectralCoordinateSplit :
    MeasurePreserving (schurFlagSpectralCoordinateSplit k m) volume volume := by
  let h := volume_measurePreserving_sumPiEquivProdPi (fun _ : SchurFlagChartIndex k m ↦ ℂ)
  let h₁ := volume_measurePreserving_piCongrLeft (fun _ : Fin k ⊕ FlagLowerEntry k ↦ ℂ)
    (schurFlagUpperEntrySplit k).symm
  let h₂ := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ FlagLowerEntry k ↦ ℂ)
  exact ((MeasurePreserving.id (volume : Measure F)).prod (h₂.comp h₁)).comp h

@[simp] theorem schurFlagSpectralCoordinateSplit_fst (x : E) :
    (schurFlagSpectralCoordinateSplit k m x).1 = schurFlagFrameCoords x := rfl

theorem schurFlagSpectralCoordinateSplit_diag (x : E) (j : Fin k) :
    (schurFlagSpectralCoordinateSplit k m x).2.1 j = schurFlagUpperDirection k m x j j := by
  let e := schurFlagUpperEntrySplit k
  let X : FlagUpperEntry k → ℂ := x ∘ Sum.inr
  change MeasurableEquiv.piCongrLeft (fun _ : Fin k ⊕ FlagLowerEntry k ↦ ℂ)
    e.symm X (.inl j) = _
  rw [piCongrLeft_complex_apply e]
  exact (schurFlagUpperDirection_apply_upper x ⟨j,j,le_rfl⟩).symm

theorem schurFlagSpectralCoordinateSplit_strict (x : E) (p : FlagLowerEntry k) :
    (schurFlagSpectralCoordinateSplit k m x).2.2 p =
      schurFlagUpperDirection k m x p.1 p.2.val := by
  let e := schurFlagUpperEntrySplit k
  let X : FlagUpperEntry k → ℂ := x ∘ Sum.inr
  change MeasurableEquiv.piCongrLeft (fun _ : Fin k ⊕ FlagLowerEntry k ↦ ℂ)
    e.symm X (.inr p) = _
  rw [piCongrLeft_complex_apply e]
  exact (schurFlagUpperDirection_apply_upper x ⟨p.2.val,p.1,p.2.property.le⟩).symm

@[simp] theorem schurFlagStrictUpperInsert_apply_strict (t : T) (p : FlagLowerEntry k) :
    schurFlagStrictUpperInsert k t p.1 p.2.val = t p := by
  unfold schurFlagStrictUpperInsert
  apply flagMatrixInsert_apply_coordinate
  intro u v h
  exact flagLowerPair_injective k (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))

theorem schurFlagStrictUpperInsert_apply_of_le (t : T) {i j : Fin k} (h : j ≤ i) :
    schurFlagStrictUpperInsert k t i j = 0 := by
  unfold schurFlagStrictUpperInsert
  apply flagMatrixInsert_apply_outside
  intro p hp
  have h₀ : p.2.val ≤ p.1 := hp.2.trans_le (h.trans_eq hp.1.symm)
  exact (not_lt_of_ge h₀) p.2.property

def schurFlagUpperOfSpectral (z : Z) (t : T) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.diagonal z + schurFlagStrictUpperInsert k t

theorem schurFlagUpperOfSpectral_isUpperTriangular (z : Z) (t : T) :
    (schurFlagUpperOfSpectral z t).IsUpperTriangular := by
  intro i j hij
  change j < i at hij
  change (Matrix.diagonal z + schurFlagStrictUpperInsert k t) i j = 0
  rw [Matrix.add_apply,Matrix.diagonal_apply_ne _ (ne_of_gt hij),
    schurFlagStrictUpperInsert_apply_of_le t hij.le,add_zero]

@[simp] theorem schurFlagUpperOfSpectral_diag (z : Z) (t : T) (j : Fin k) :
    schurFlagUpperOfSpectral z t j j = z j := by
  rw [schurFlagUpperOfSpectral,Matrix.add_apply,Matrix.diagonal_apply_eq,
    schurFlagStrictUpperInsert_apply_of_le t le_rfl,add_zero]

theorem schurFlagUpperOfSpectral_strict (z : Z) (t : T) (p : FlagLowerEntry k) :
    schurFlagUpperOfSpectral z t p.1 p.2.val = t p := by
  rw [schurFlagUpperOfSpectral,Matrix.add_apply,Matrix.diagonal_apply_ne _ (ne_of_lt p.2.property),
    schurFlagStrictUpperInsert_apply_strict,zero_add]

theorem schurFlagUpperOfSpectral_readout
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsUpperTriangular) :
    schurFlagUpperOfSpectral (fun j ↦ A j j) (schurFlagStrictUpperReadout k A) = A := by
  ext i j
  rcases lt_trichotomy i j with h|rfl|h
  · exact schurFlagUpperOfSpectral_strict _ _ ⟨i,j,h⟩
  · exact schurFlagUpperOfSpectral_diag _ _ i
  · rw [schurFlagUpperOfSpectral_isUpperTriangular _ _ h,hA h]

theorem schurFlagUpperDirection_spectral (x : E) :
    schurFlagUpperDirection k m x =
      schurFlagUpperOfSpectral (schurFlagSpectralCoordinateSplit k m x).2.1
        (schurFlagSpectralCoordinateSplit k m x).2.2 := by
  have h₁ : (schurFlagSpectralCoordinateSplit k m x).2.1 =
      fun j ↦ schurFlagUpperDirection k m x j j :=
    funext (schurFlagSpectralCoordinateSplit_diag x)
  have h₂ : (schurFlagSpectralCoordinateSplit k m x).2.2 =
      schurFlagStrictUpperReadout k (schurFlagUpperDirection k m x) :=
    funext (schurFlagSpectralCoordinateSplit_strict x)
  rw [h₁,h₂,schurFlagUpperOfSpectral_readout _ (schurFlagUpperDirection_isUpperTriangular x)]

end NHBandPoisson
