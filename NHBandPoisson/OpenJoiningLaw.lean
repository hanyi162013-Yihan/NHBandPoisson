module

public import NHBandPoisson.OpenGapDiagonalMoment

/-! Off-diagonal joining matrices and internal gaps are observable through
explicit coordinate embeddings. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W ℓ n : ℕ}

def openJoiningEntryEmbedding (W : ℕ) {b c : Fin ℓ} (h : OpenAdjacent b c) :
    SupportedBoxEntry (fullBoxSupport W 1) ↪ OpenDirectedEntry W ℓ where
  toFun j := ⟨((b,j.val.1.2),(c,j.val.2.2)),h⟩
  inj' := fun _ _ he ↦ Subtype.ext (Prod.ext
    (Prod.ext (Subsingleton.elim _ _) (congrArg (fun x : OpenDirectedEntry W ℓ ↦ x.val.1.2) he))
    (Prod.ext (Subsingleton.elim _ _) (congrArg (fun x : OpenDirectedEntry W ℓ ↦ x.val.2.2) he)))

theorem openJoiningEntryEmbedding_assemble (x : OpenDirectedEntry W ℓ → ℂ)
    {b c : Fin ℓ} (h : OpenAdjacent b c) :
    extractBlock (assembleOpen x) b c =
      extractBlock (assembleDenseBox (fun j ↦ x (openJoiningEntryEmbedding W h j))) 0 0 := by
  ext i j
  simp only [extractBlock,Matrix.of_apply,assembleOpen,dite_eq_left h]
  rfl

theorem matrixSquareMass_extractBlock_single (A : BandMatrix W 1) :
    matrixSquareMass (extractBlock A 0 0)=matrixSquareMass A :=
  matrixSquareMass_submatrix_equiv A (oneBlockSiteEquiv W) (oneBlockSiteEquiv W)

theorem measurable_extractBlock (W : ℕ) (b c : Fin ℓ) :
    Measurable (fun A : BandMatrix W ℓ ↦ extractBlock A b c) :=
  (continuous_id.matrix_submatrix (fun i : Fin W ↦ (b,i)) (fun j : Fin W ↦ (c,j))).measurable

theorem lintegral_openJoiningSquareMassPower_eq_dense {b c : Fin ℓ} (h : OpenAdjacent b c) (p : ℝ) :
    (∫⁻ A, squareMassPower p (extractBlock A b c) ∂openMatrixLaw W ℓ)=
      ∫⁻ A, squareMassPower p A ∂denseBoxLaw W W 1 := by
  let J := openJoiningEntryEmbedding W h
  let f (Y : BandMatrix W 1) := squareMassPower p (extractBlock Y 0 0)
  have hf : Measurable f :=
    (measurable_squareMassPower p).comp (measurable_extractBlock W (0 : Fin 1) 0)
  let F (A : BandMatrix W ℓ) := squareMassPower p (extractBlock A b c)
  have hF : Measurable F :=
    (measurable_squareMassPower p).comp (measurable_extractBlock W b c)
  have hA : MeasurePreserving assembleOpen (openSampleLaw W ℓ) (openMatrixLaw W ℓ) :=
    ⟨(continuous_assembleOpen W ℓ).measurable,rfl⟩
  have hD : MeasurePreserving assembleDenseBox
      (Measure.pi (fun _ : SupportedBoxEntry (fullBoxSupport W 1) ↦ entryLaw W)) (denseBoxLaw W W 1) :=
    ⟨(continuous_assembleDenseBox W 1).measurable,rfl⟩
  calc
    _ = ∫⁻ x, F (assembleOpen x) ∂openSampleLaw W ℓ := (hA.lintegral_comp hF).symm
    _ = ∫⁻ x, f (assembleDenseBox (fun j ↦ x (J j))) ∂openSampleLaw W ℓ :=
      lintegral_congr fun x ↦ congrArg (squareMassPower p) (openJoiningEntryEmbedding_assemble x h)
    _ = ∫⁻ Y, f Y ∂denseBoxLaw W W 1 :=
      (hD.comp (measurePreserving_pi_restrict_embedding J (entryLaw W))).lintegral_comp hf
    _ = _ := by
      unfold f squareMassPower
      simp_rw [matrixSquareMass_extractBlock_single]

theorem lintegral_openJoiningSquareMassPower_le (hW : 0<W) {b c : Fin ℓ} (h : OpenAdjacent b c)
    {p : ℝ} (hp : 0≤p) (hp' : p≤1) :
    (∫⁻ A, squareMassPower p (extractBlock A b c) ∂openMatrixLaw W ℓ)≤
      ENNReal.ofReal (2*(W : ℝ)) := by
  rw [lintegral_openJoiningSquareMassPower_eq_dense h p]
  exact lintegral_denseJoiningBond_le hW hp hp' 

theorem extractBlock_shiftedBandMatrix_of_ne (A : BandMatrix W ℓ) (z : ℂ) {b c : Fin ℓ} (h : b≠c) :
    extractBlock (shiftedBandMatrix A z) b c=extractBlock A b c := by
  ext i j
  simp [extractBlock,shiftedBandMatrix,h]

def openGapInternalEntryEmbedding (W : ℕ) (g : Fin (n+1) → ℕ) (b : Fin (n+1)) :
    OpenDirectedEntry W (g b) ↪ OpenDirectedEntry W (openGapCells g) :=
  openIntervalEntryEmbedding W (openGapOffset g b.val+1) (openGapInterior_bound g b)

theorem openGapInternalSite_eq_interval (W : ℕ) (g : Fin (n+1) → ℕ) (b : Fin (n+1)) :
    openGapInternalSite (W := W) g b = ⇑(boxIntervalSiteEmbedding W (openGapOffset g b.val+1) (openGapInterior_bound g b)) := by
  funext j
  exact Prod.ext (openGapInterior_eq_interval g b j.1) rfl

theorem openGapInternalEntryEmbedding_assemble (g : Fin (n+1) → ℕ)
    (x : OpenDirectedEntry W (openGapCells g) → ℂ) (b : Fin (n+1)) :
    openGapInternalMatrix g (assembleOpen x) b =
      assembleOpen (fun j ↦ x (openGapInternalEntryEmbedding W g b j)) := by
  unfold openGapInternalMatrix
  rw [openGapInternalSite_eq_interval]
  ext i j
  let s := openGapOffset g b.val+1
  let h := openGapInterior_bound g b
  have he := openAdjacent_boxInterval_iff s h i.1 j.1
  by_cases hA : OpenAdjacent i.1 j.1
  · have hB : OpenAdjacent ((boxIntervalSiteEmbedding W (openGapOffset g b.val+1) (openGapInterior_bound g b)) i).1
        ((boxIntervalSiteEmbedding W (openGapOffset g b.val+1) (openGapInterior_bound g b)) j).1 := he.mpr hA
    simp only [Matrix.submatrix_apply,assembleOpen,dite_eq_left hA,dite_eq_left hB]
    rfl
  · have hB : ¬OpenAdjacent ((boxIntervalSiteEmbedding W (openGapOffset g b.val+1) (openGapInterior_bound g b)) i).1
        ((boxIntervalSiteEmbedding W (openGapOffset g b.val+1) (openGapInterior_bound g b)) j).1 := mt he.mp hA
    simp only [Matrix.submatrix_apply,assembleOpen,dite_eq_right hA,dite_eq_right hB]

theorem openMatrixLaw_map_gapInternal (W : ℕ) (g : Fin (n+1) → ℕ) (b : Fin (n+1)) :
    (openMatrixLaw W (openGapCells g)).map (fun A ↦ openGapInternalMatrix g A b) = openMatrixLaw W (g b) := by
  have he : (fun A : BandMatrix W (openGapCells g) ↦ openGapInternalMatrix g A b) =
      fun A ↦ A.submatrix (boxIntervalSiteEmbedding W (openGapOffset g b.val+1) (openGapInterior_bound g b))
        (boxIntervalSiteEmbedding W (openGapOffset g b.val+1) (openGapInterior_bound g b)) := by
    funext A
    unfold openGapInternalMatrix
    rw [openGapInternalSite_eq_interval]
  rw [he]
  exact openMatrixLaw_map_boxInterval W _ _

end NHBandPoisson
