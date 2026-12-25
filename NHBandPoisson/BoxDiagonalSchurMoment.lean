module

public import NHBandPoisson.DeletedBlockSchur
public import NHBandPoisson.EntrySplitMoment

/-! Condition on the exterior of one block in a Gaussian box. Its
diagonal resolvent factor costs a uniform inverse moment. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

def assembleSupportedBox (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (x : SupportedBoxEntry P → ℂ) : BandMatrix W ℓ :=
  fun i j ↦ if h : P (i,j) then x ⟨(i,j),h⟩ else 0

theorem continuous_assembleSupportedBox (P : BoxEntrySupport W ℓ) [DecidablePred P] :
    Continuous (assembleSupportedBox P) := by
  apply continuous_matrix
  intro i j
  by_cases h : P (i,j)
  · simpa only [assembleSupportedBox,dite_eq_left h] using
      (continuous_apply (⟨(i,j),h⟩ : SupportedBoxEntry P))
  · simpa only [assembleSupportedBox,dite_eq_right h] using
      (continuous_const (y := (0 : ℂ)) : Continuous (fun _ : SupportedBoxEntry P → ℂ ↦ (0 : ℂ)))

noncomputable def supportedBoxLaw (P : BoxEntrySupport W ℓ) [DecidablePred P] : Measure (BandMatrix W ℓ) :=
  (Measure.pi (fun _ : SupportedBoxEntry P ↦ entryLaw W)).map (assembleSupportedBox P)

def boxBondEntryEmbedding (P : BoxEntrySupport W ℓ) (a b : Fin ℓ)
    (hP : ∀ i j : Fin W, P ((a,i),(b,j))) :
    SupportedBoxEntry (fullBoxSupport W 1) ↪ SupportedBoxEntry P where
  toFun j := ⟨((a,j.val.1.2),(b,j.val.2.2)),hP _ _⟩
  inj' := fun _ _ h ↦ Subtype.ext (Prod.ext
    (Prod.ext (Subsingleton.elim _ _) (congrArg (fun x : SupportedBoxEntry P ↦ x.val.1.2) h))
    (Prod.ext (Subsingleton.elim _ _) (congrArg (fun x : SupportedBoxEntry P ↦ x.val.2.2) h)))

theorem boxBondEntryEmbedding_exteriorEq (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (a b : Fin ℓ) (hP : ∀ i j : Fin W, P ((a,i),(b,j)))
    (d d' : SupportedBoxEntry (fullBoxSupport W 1) → ℂ)
    (x : EntryEmbeddingExterior (boxBondEntryEmbedding P a b hP) → ℂ) :
    bondExteriorEq a b
      (assembleSupportedBox P ((entrySplitEmbedding (boxBondEntryEmbedding P a b hP)).symm (d,x)))
      (assembleSupportedBox P ((entrySplitEmbedding (boxBondEntryEmbedding P a b hP)).symm (d',x))) := by
  intro i j hij
  by_cases hp : P (i,j)
  · simp only [assembleSupportedBox,dite_eq_left hp]
    let E := boxBondEntryEmbedding P a b hP
    let t : SupportedBoxEntry P := ⟨(i,j),hp⟩
    have hb : t∉Set.range E := by
      rintro ⟨u,hu⟩
      have hi : a=i.1 := congrArg (fun v : SupportedBoxEntry P ↦ v.val.1.1) hu
      have hj : b=j.1 := congrArg (fun v : SupportedBoxEntry P ↦ v.val.2.1) hu
      rcases hij with hi' | hj'
      · exact hi' hi.symm
      · exact hj' hj.symm
    let c : EntryEmbeddingExterior E := ⟨t,hb⟩
    exact (entrySplitEmbedding_symm_apply_outside E d x c).trans
      (entrySplitEmbedding_symm_apply_outside E d' x c).symm
  · simp only [assembleSupportedBox,dite_eq_right hp]

theorem extractBlock_assembleSupportedBox_split (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (a b : Fin ℓ) (hP : ∀ i j : Fin W, P ((a,i),(b,j)))
    (d : SupportedBoxEntry (fullBoxSupport W 1) → ℂ)
    (x : EntryEmbeddingExterior (boxBondEntryEmbedding P a b hP) → ℂ) :
    extractBlock (assembleSupportedBox P ((entrySplitEmbedding (boxBondEntryEmbedding P a b hP)).symm (d,x))) a b =
      extractBlock (assembleDenseBox d) 0 0 := by
  ext i j
  simp only [extractBlock,Matrix.of_apply,assembleSupportedBox,dite_eq_left (hP i j),assembleDenseBox]
  let u : SupportedBoxEntry (fullBoxSupport W 1) := ⟨((0,i),(0,j)),trivial⟩
  exact entrySplitEmbedding_symm_apply_inside (boxBondEntryEmbedding P a b hP) d x u

theorem extractBlock_shiftedBandMatrix_diag (A : BandMatrix W ℓ) (z : ℂ) (a : Fin ℓ) :
    extractBlock (shiftedBandMatrix A z) a a=extractBlock A a a-z • 1 :=
  submatrix_shiftedBandMatrix A z (blockSiteEmbedding W a)

theorem ae_open_deletedBlock_det_ne_zero (hW : 0<W) (z : ℂ) (a : Fin ℓ) :
    ∀ᵐ A ∂openMatrixLaw W ℓ, (shiftedBandMatrix A z).det≠0 ∧
      (deletedBlockMatrix (shiftedBandMatrix A z) a).det≠0 := by
  have h₁ := ae_open_det_shift_submatrix_ne_zero hW (Function.Embedding.refl (Site W ℓ)) z
  have h₂ := ae_open_det_shift_submatrix_ne_zero hW (deletedBlockSiteEmbedding W a) z
  filter_upwards [h₁,h₂] with A hA hD
  exact ⟨hA,by
    change ((shiftedBandMatrix A z).submatrix (deletedBlockSiteEmbedding W a) (deletedBlockSiteEmbedding W a)).det≠0
    rwa [submatrix_shiftedBandMatrix]⟩

theorem ae_ring_deletedBlock_det_ne_zero (hW : 0<W) (z : ℂ) (a : Fin ℓ) :
    ∀ᵐ A ∂matrixLaw W ℓ, (shiftedBandMatrix A z).det≠0 ∧
      (deletedBlockMatrix (shiftedBandMatrix A z) a).det≠0 := by
  have h₁ := ae_ring_det_shift_submatrix_ne_zero hW (Function.Embedding.refl (Site W ℓ)) z
  have h₂ := ae_ring_det_shift_submatrix_ne_zero hW (deletedBlockSiteEmbedding W a) z
  filter_upwards [h₁,h₂] with A hA hD
  exact ⟨hA,by
    change ((shiftedBandMatrix A z).submatrix (deletedBlockSiteEmbedding W a) (deletedBlockSiteEmbedding W a)).det≠0
    rwa [submatrix_shiftedBandMatrix]⟩

/-- The diagonal Green block can be averaged while keeping a measurable
nonnegative observable of all exterior entries fixed. -/
theorem lintegral_boxDiagonalSchurMoment_weighted_le (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (hW : 0<W) (a : Fin ℓ) (hP : ∀ i j : Fin W, P ((a,i),(a,j))) (z : ℂ) {p : ℝ}
    (hp : 0<p) (hp' : p<1)
    (hDet : ∀ᵐ A ∂supportedBoxLaw P, (shiftedBandMatrix A z).det≠0 ∧
      (deletedBlockMatrix (shiftedBandMatrix A z) a).det≠0)
    (g : BandMatrix W ℓ → ℝ≥0∞) (hg : Measurable g)
    (hgExt : ∀ A B, blockExteriorEq a A B → g A=g B) :
    (∫⁻ A, squareMassPower p (extractBlock (shiftedBandMatrix A z)⁻¹ a a)*g A ∂supportedBoxLaw P) ≤
      gaussianDiagonalInverseBound W W p*∫⁻ A, g A ∂supportedBoxLaw P := by
  let E := boxBondEntryEmbedding P a a hP
  let Z : Matrix (Fin W) (Fin W) ℂ := z • 1
  let T (A : BandMatrix W ℓ) := deletedBlockSchurShift (shiftedBandMatrix A z) a-Z
  let F (A : BandMatrix W ℓ) := squareMassPower p ((T A+extractBlock A a a)⁻¹)
  have hT : Measurable T :=
    ((measurable_deletedBlockSchurShift W a).comp (continuous_shiftedBandMatrix z).measurable).sub_const Z
  have hSum : Measurable (fun A ↦ T A+extractBlock A a a) := by
    apply Measurable.of_eval_matrix
    intro i j
    exact (hT.eval_matrix (i := i) (j := j)).add ((measurable_extractBlock W a a).eval_matrix (i := i) (j := j))
  have hF : Measurable F := (measurable_squareMassPower p).comp
    (measurable_complexMatrixInverse.comp hSum)
  have hAE : (fun A ↦ squareMassPower p (extractBlock (shiftedBandMatrix A z)⁻¹ a a)*g A)
      =ᵐ[supportedBoxLaw P] (fun A ↦ F A*g A) := by
    filter_upwards [hDet] with A hA
    rw [extractBlock_inv_diag_eq_deletedBlockSchur _ a hA.1 hA.2,extractBlock_shiftedBandMatrix_diag]
    have hh : deletedBlockSchurShift (shiftedBandMatrix A z) a+(extractBlock A a a-Z)=
        T A+extractBlock A a a := by unfold T; abel
    rw [hh]
  let ν := Measure.pi (fun _ : SupportedBoxEntry (fullBoxSupport W 1) ↦ entryLaw W)
  have hD : MeasurePreserving assembleDenseBox ν (denseBoxLaw W W 1) :=
    ⟨(continuous_assembleDenseBox W 1).measurable,rfl⟩
  let R (d : SupportedBoxEntry (fullBoxSupport W 1) → ℂ) (x : EntryEmbeddingExterior E → ℂ) :=
    assembleSupportedBox P ((entrySplitEmbedding E).symm (d,x))
  have hB (x : EntryEmbeddingExterior E → ℂ) : (∫⁻ d, F (R d x) ∂ν)≤gaussianDiagonalInverseBound W W p := by
    let M := T (R (fun _ ↦ 0) x)
    let H (Y : BandMatrix W 1) := squareMassPower p (M+extractBlock Y 0 0)⁻¹
    have hH : Measurable H := (measurable_squareMassPower p).comp
      (measurable_complexMatrixInverse.comp ((measurable_extractBlock W (0 : Fin 1) 0).const_add M))
    calc
      _ = ∫⁻ d, H (assembleDenseBox d) ∂ν := by
        apply lintegral_congr
        intro d
        have hT' : T (R d x)=M := by
          unfold T M
          rw [deletedBlockSchurShift_eq_of_exterior
            (blockExteriorEq_shifted (boxBondEntryEmbedding_exteriorEq P a a hP d (fun _ ↦ 0) x) z)]
        unfold F H
        rw [hT',show extractBlock (R d x) a a=extractBlock (assembleDenseBox d) 0 0 from
          extractBlock_assembleSupportedBox_split P a a hP d x]
      _ = ∫⁻ Y, H Y ∂denseBoxLaw W W 1 := hD.lintegral_comp hH
      _ ≤ _ := lintegral_denseDiagonalInverseBlock_le hW M hp hp'
  rw [lintegral_congr_ae hAE]
  unfold supportedBoxLaw
  rw [lintegral_map (show Measurable (fun A ↦ F A*g A) from hF.mul hg)
      (continuous_assembleSupportedBox P).measurable,
    lintegral_map hg (continuous_assembleSupportedBox P).measurable]
  exact lintegral_entrySplit_weighted_le E (entryLaw W) _
    (F ∘ assembleSupportedBox P) (g ∘ assembleSupportedBox P)
    (hF.comp (continuous_assembleSupportedBox P).measurable)
    (hg.comp (continuous_assembleSupportedBox P).measurable) hB
    (fun d d' x ↦ hgExt _ _ (boxBondEntryEmbedding_exteriorEq P a a hP d d' x))

theorem lintegral_openDiagonalSchurMoment_weighted_le (hW : 0<W) (a : Fin ℓ) (z : ℂ) {p : ℝ}
    (hp : 0<p) (hp' : p<1) (g : BandMatrix W ℓ → ℝ≥0∞) (hg : Measurable g)
    (hgExt : ∀ A B, blockExteriorEq a A B → g A=g B) :
    (∫⁻ A, squareMassPower p (extractBlock (shiftedBandMatrix A z)⁻¹ a a)*g A ∂openMatrixLaw W ℓ)≤
      gaussianDiagonalInverseBound W W p*∫⁻ A, g A ∂openMatrixLaw W ℓ :=
  lintegral_boxDiagonalSchurMoment_weighted_le (fun v ↦ OpenAdjacent v.1.1 v.2.1)
    hW a (fun _ _ ↦ Or.inl rfl) z hp hp' (ae_open_deletedBlock_det_ne_zero hW z a) g hg hgExt

theorem lintegral_ringDiagonalSchurMoment_weighted_le (hW : 0<W) (a : Fin ℓ) (z : ℂ) {p : ℝ}
    (hp : 0<p) (hp' : p<1) (g : BandMatrix W ℓ → ℝ≥0∞) (hg : Measurable g)
    (hgExt : ∀ A B, blockExteriorEq a A B → g A=g B) :
    (∫⁻ A, squareMassPower p (extractBlock (shiftedBandMatrix A z)⁻¹ a a)*g A ∂matrixLaw W ℓ)≤
      gaussianDiagonalInverseBound W W p*∫⁻ A, g A ∂matrixLaw W ℓ :=
  lintegral_boxDiagonalSchurMoment_weighted_le (fun v ↦ Adjacent v.1.1 v.2.1)
    hW a (fun _ _ ↦ Or.inl rfl) z hp hp' (ae_ring_deletedBlock_det_ne_zero hW z a) g hg hgExt

end NHBandPoisson
