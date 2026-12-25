module

public import NHBandPoisson.BoxDiagonalSchurMoment
public import NHBandPoisson.OpenKernelRetainedRows

/-! Gaussian row coordinates for a block support with all diagonal
entries present. Both the ordinary path and the ring use these coordinates. -/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace NHBandPoisson

structure BandPairSupport (ℓ : ℕ) where
  adjacent : Fin ℓ → Fin ℓ → Prop
  decidableAdjacent : DecidableRel adjacent
  diagonal : ∀ i, adjacent i i

instance {ℓ : ℕ} (S : BandPairSupport ℓ) : DecidableRel S.adjacent :=
  S.decidableAdjacent

def BandPairSupport.path (ℓ : ℕ) : BandPairSupport ℓ where
  adjacent := OpenAdjacent
  decidableAdjacent _ _ := inferInstance
  diagonal _ := Or.inl rfl

def BandPairSupport.ring (ℓ : ℕ) : BandPairSupport ℓ where
  adjacent := Adjacent
  decidableAdjacent _ _ := inferInstance
  diagonal _ := Or.inl rfl

variable {W ℓ : ℕ}

abbrev BandPairSupport.entries (S : BandPairSupport ℓ) (W : ℕ) : BoxEntrySupport W ℓ :=
  fun p ↦ S.adjacent p.1.1 p.2.1

abbrev BandPairActive (S : BandPairSupport ℓ) (r : Site W ℓ) :=
  BoxRowColumns (S.entries W) r

def bandPairDiagonalLabel (S : BandPairSupport ℓ) (r : Site W ℓ) : BandPairActive S r :=
  ⟨r,S.diagonal _⟩

abbrev BandPairRows (S : BandPairSupport ℓ) (W : ℕ) :=
  ∀ r : Site W ℓ, BandPairActive S r → ℂ

def bandPairRowIndexEquiv (S : BandPairSupport ℓ) (W : ℕ) :
    (Σ r : Site W ℓ, BandPairActive S r) ≃ SupportedBoxEntry (S.entries W) where
  toFun p := ⟨(p.1,p.2.val),p.2.property⟩
  invFun p := ⟨p.val.1,⟨p.val.2,p.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def assembleBandPairRows (S : BandPairSupport ℓ) (y : BandPairRows S W) : BandMatrix W ℓ :=
  fun r j ↦ if h : S.adjacent r.1 j.1 then y r ⟨j,h⟩ else 0

theorem continuous_assembleBandPairRows (S : BandPairSupport ℓ) :
    Continuous (assembleBandPairRows (W := W) S) := by
  apply continuous_matrix
  intro r j
  unfold assembleBandPairRows
  split
  · rename_i h
    exact (continuous_apply (⟨j,h⟩ : BandPairActive S r)).comp (continuous_apply r)
  · exact continuous_const

noncomputable def splitBandPairRows (S : BandPairSupport ℓ) (W : ℕ) :
    (SupportedBoxEntry (S.entries W) → ℂ) ≃ᵐ BandPairRows S W :=
  (MeasurableEquiv.piCongrLeft (fun _ : Σ r : Site W ℓ, BandPairActive S r ↦ ℂ)
    (bandPairRowIndexEquiv S W).symm).trans
      (MeasurableEquiv.piCurry (fun (r : Site W ℓ) (_ : BandPairActive S r) ↦ ℂ))

theorem measurePreserving_splitBandPairRows (S : BandPairSupport ℓ) (W : ℕ)
    (μ : Measure ℂ) [SigmaFinite μ] :
    MeasurePreserving (splitBandPairRows S W)
      (Measure.pi fun _ : SupportedBoxEntry (S.entries W) ↦ μ)
      (Measure.pi fun r : Site W ℓ ↦ Measure.pi fun _ : BandPairActive S r ↦ μ) := by
  exact (measurePreserving_piCurry (fun (r : Site W ℓ) (_ : BandPairActive S r) ↦ μ)).comp
    (measurePreserving_piCongrLeft (fun _ : Σ r : Site W ℓ, BandPairActive S r ↦ μ)
      (bandPairRowIndexEquiv S W).symm)

theorem assembleBandPairRows_split (S : BandPairSupport ℓ) (y : SupportedBoxEntry (S.entries W) → ℂ) :
    assembleBandPairRows S (splitBandPairRows S W y)=assembleSupportedBox (S.entries W) y := by
  funext r j
  unfold assembleBandPairRows assembleSupportedBox
  by_cases h : S.adjacent r.1 j.1
  · rw [dite_eq_left h,dite_eq_left h]
    exact piCongrLeft_complex_apply (bandPairRowIndexEquiv S W) y ⟨r,⟨j,h⟩⟩
  · rw [dite_eq_right h,dite_eq_right h]

noncomputable def bandPairMatrixLaw (S : BandPairSupport ℓ) (W : ℕ) : Measure (BandMatrix W ℓ) :=
  supportedBoxLaw (S.entries W)

theorem bandPairMatrixLaw_eq_map_rows (S : BandPairSupport ℓ) (W : ℕ) :
    bandPairMatrixLaw S W =
      (Measure.pi fun r : Site W ℓ ↦ Measure.pi fun _ : BandPairActive S r ↦ entryLaw W).map
        (assembleBandPairRows S) := by
  rw [← (measurePreserving_splitBandPairRows S W (entryLaw W)).map_eq,
    Measure.map_map (continuous_assembleBandPairRows S).measurable (splitBandPairRows S W).measurable]
  unfold bandPairMatrixLaw supportedBoxLaw
  congr 1

@[simp] theorem bandPairMatrixLaw_path (W ℓ : ℕ) :
    bandPairMatrixLaw (.path ℓ) W=openMatrixLaw W ℓ := rfl

@[simp] theorem bandPairMatrixLaw_ring (W ℓ : ℕ) :
    bandPairMatrixLaw (.ring ℓ) W=matrixLaw W ℓ := rfl

theorem bandPairMatrixLaw_eq_map_splitRow (S : BandPairSupport ℓ) (i : Site W ℓ) :
    bandPairMatrixLaw S W =
      ((Measure.pi (fun _ : BoxRowExterior (S.entries W) i ↦ entryLaw W)).prod
        (Measure.pi (fun _ : BoxRowColumns (S.entries W) i ↦ entryLaw W))).map
          (assembleSplitBoxRow (S.entries W) i) := by
  let P := S.entries W
  have he : assembleSplitBoxRow P i ∘ splitBoxRow P i = assembleSupportedBox P := by
    funext x j k
    exact assembleSplitBoxRow_splitBoxRow P i x j k
  unfold bandPairMatrixLaw supportedBoxLaw
  rw [← he, ← Measure.map_map (continuous_assembleSplitBoxRow P i).measurable
    (splitBoxRow P i).measurable, map_splitBoxRow P i]

end NHBandPoisson
