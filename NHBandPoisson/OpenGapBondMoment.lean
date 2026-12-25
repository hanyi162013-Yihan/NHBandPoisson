module

public import NHBandPoisson.OpenJoiningLaw
public import NHBandPoisson.OpenGapBondIndependence

/-! The moment across an eliminated gap is bounded by the open-chain
endpoint moment times the two joining-bond moments. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {W n r : ℕ}

noncomputable def openEndpointMoment (W r : ℕ) (hr : 0<r) (z : ℂ) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ A, squareMassPower p ((shiftedBandMatrix A z)⁻¹.submatrix
    (openGapFirstSiteEmbedding W hr) (openGapLastSiteEmbedding W hr)) ∂openMatrixLaw W r

theorem squareMassPower_mul_le {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    {p : ℝ} (hp : 0≤p) (A : Matrix I J ℂ) (B : Matrix J K ℂ) :
    squareMassPower p (A*B) ≤ squareMassPower p A*squareMassPower p B := by
  unfold squareMassPower
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (matrixSquareMass_nonneg A) p),
    ← Real.mul_rpow (matrixSquareMass_nonneg A) (matrixSquareMass_nonneg B)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (matrixSquareMass_nonneg _) (matrixSquareMass_mul_le A B) hp)

theorem lintegral_openGapBond_empty_le_of_bound (g : Fin (n+1) → ℕ) (e : Fin n)
    (he : g e.castSucc=0) (z : ℂ) (p : ℝ) (K : ℝ≥0∞)
    (hDense : (∫⁻ A, squareMassPower p A ∂denseBoxLaw W W 1)≤K) :
    (∫⁻ A, squareMassPower p (openForwardBlock (openGapCompressed g (shiftedBandMatrix A z)) e)
      ∂openMatrixLaw W (openGapCells g)) ≤ K := by
  let b := openGapKept g e.castSucc
  let c := openGapKept g e.succ
  have hAdj : OpenAdjacent b c :=
    (openAdjacent_gapKept_iff g _ _).mpr (Or.inr (Or.inl ⟨rfl,he⟩))
  have hNe : b≠c := by
    intro h
    have hEq := congrArg (Fin.val : Fin (n+1) → ℕ) (openGapKept_injective g h)
    simp at hEq
  calc
    _ = ∫⁻ A, squareMassPower p (extractBlock A b c) ∂openMatrixLaw W (openGapCells g) := by
      apply lintegral_congr_ae
      filter_upwards [ae_openMatrixLaw_supported W (openGapCells g)] with A hA
      rw [openForwardBlock_gapCompressed_empty g _ (openPathSupportedMatrix_shift A hA z) e he,
        extractBlock_shiftedBandMatrix_of_ne A z hNe]
    _ ≤ _ := by
      rw [lintegral_openJoiningSquareMassPower_eq_dense hAdj p]
      exact hDense

theorem lintegral_openGapBond_nonempty_le_of_bound (g : Fin (n+1) → ℕ) (e : Fin n)
    (he : 0<g e.castSucc) (z : ℂ) {p : ℝ} (hp : 0≤p) (K : ℝ≥0∞)
    (hDense : (∫⁻ A, squareMassPower p A ∂denseBoxLaw W W 1)≤K) :
    (∫⁻ A, squareMassPower p (openForwardBlock (openGapCompressed g (shiftedBandMatrix A z)) e)
      ∂openMatrixLaw W (openGapCells g)) ≤
      K*openEndpointMoment W (g e.castSucc) he z p*K := by
  let b := e.castSucc
  let c := e.succ
  have hb : 0<g b := he
  let u : Fin (g b) := ⟨0,he⟩
  let v : Fin (g b) := ⟨g b-1,by omega⟩
  let κ := openGapKept g b
  let κ' := openGapKept g c
  let ι := openGapInterior g b u
  let ι' := openGapInterior g b v
  have hIn : OpenAdjacent κ ι := (openAdjacent_gapKept_interior_iff g b b u).mpr (Or.inl ⟨rfl,rfl⟩)
  have hOut : OpenAdjacent ι' κ' := openAdjacent_comm.mpr
    ((openAdjacent_gapKept_interior_iff g c b v).mpr (Or.inr ⟨rfl,by change g b-1+1=g b; omega⟩))
  let μ := openMatrixLaw W (openGapCells g)
  let ν := openSampleLaw W (openGapCells g)
  let B (A : BandMatrix W (openGapCells g)) := squareMassPower p (extractBlock A κ ι)
  let C (A : BandMatrix W (openGapCells g)) := squareMassPower p (extractBlock A ι' κ')
  let J (Y : BandMatrix W (g b)) := squareMassPower p ((shiftedBandMatrix Y z)⁻¹.submatrix
    (openGapFirstSiteEmbedding W he) (openGapLastSiteEmbedding W he))
  let D (A : BandMatrix W (openGapCells g)) := J (openGapInternalMatrix g A b)
  have hB : Measurable B :=
    (measurable_squareMassPower p).comp (measurable_extractBlock W κ ι)
  have hC : Measurable C :=
    (measurable_squareMassPower p).comp (measurable_extractBlock W ι' κ')
  have hJ : Measurable J := (measurable_squareMassPower p).comp
    ((continuous_id.matrix_submatrix _ _).measurable.comp
      (measurable_complexMatrixInverse.comp (continuous_shiftedBandMatrix z).measurable))
  have hM : Measurable (fun A : BandMatrix W (openGapCells g) ↦ openGapInternalMatrix g A b) :=
    (continuous_id.matrix_submatrix _ _).measurable
  have hD : Measurable D := hJ.comp hM
  let EB := openJoiningEntryEmbedding W hIn
  let ED := openGapInternalEntryEmbedding W g b
  let EC := openJoiningEntryEmbedding W hOut
  have hED (j : OpenDirectedEntry W (g b)) :
      (ED j).val=(openGapInternalSite g b j.val.1,openGapInternalSite g b j.val.2) := by
    simp only [openGapInternalSite_eq_interval]
    rfl
  have hBD : Disjoint (Set.range EB) (Set.range ED) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,h⟩
    have hl : (ED j).val.1.1=openGapInterior g b j.val.1.1 :=
      congrArg (fun q : Site W (openGapCells g) × Site W (openGapCells g) ↦ q.1.1) (hED j)
    exact openGapKept_ne_interior g b b j.val.1.1
      ((congrArg (fun q : OpenDirectedEntry W (openGapCells g) ↦ q.val.1.1) h).symm.trans hl)
  have hBC : Disjoint (Set.range EB) (Set.range EC) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,h⟩
    exact openGapKept_ne_interior g b b v
      (congrArg (fun q : OpenDirectedEntry W (openGapCells g) ↦ q.val.1.1) h).symm
  have hDC : Disjoint (Set.range ED) (Set.range EC) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,h⟩
    have hl : (ED i).val.2.1=openGapInterior g b i.val.2.1 :=
      congrArg (fun q : Site W (openGapCells g) × Site W (openGapCells g) ↦ q.2.1) (hED i)
    exact openGapKept_ne_interior g c b i.val.2.1
      ((congrArg (fun q : OpenDirectedEntry W (openGapCells g) ↦ q.val.2.1) h).trans hl)
  let f (x : SupportedBoxEntry (fullBoxSupport W 1) → ℂ) :=
    squareMassPower p (extractBlock (assembleDenseBox x) 0 0)
  let d (x : OpenDirectedEntry W (g b) → ℂ) := J (assembleOpen x)
  have hf : Measurable f := (measurable_squareMassPower p).comp
    ((measurable_extractBlock W (0 : Fin 1) 0).comp (continuous_assembleDenseBox W 1).measurable)
  have hd : Measurable d := hJ.comp (continuous_assembleOpen W (g b)).measurable
  have hBE (x : OpenDirectedEntry W (openGapCells g) → ℂ) :
      B (assembleOpen x)=f (fun j ↦ x (EB j)) :=
    congrArg (squareMassPower p) (openJoiningEntryEmbedding_assemble x hIn)
  have hDE (x : OpenDirectedEntry W (openGapCells g) → ℂ) :
      D (assembleOpen x)=d (fun j ↦ x (ED j)) :=
    congrArg J (openGapInternalEntryEmbedding_assemble g x b)
  have hCE (x : OpenDirectedEntry W (openGapCells g) → ℂ) :
      C (assembleOpen x)=f (fun j ↦ x (EC j)) :=
    congrArg (squareMassPower p) (openJoiningEntryEmbedding_assemble x hOut)
  have hA : MeasurePreserving assembleOpen ν μ :=
    ⟨(continuous_assembleOpen W (openGapCells g)).measurable,rfl⟩
  have hProd : (∫⁻ A, B A*D A*C A ∂μ) =
      (∫⁻ A, B A ∂μ)*(∫⁻ A, D A ∂μ)*(∫⁻ A, C A ∂μ) := by
    rw [← hA.lintegral_comp (show Measurable (fun A ↦ B A*D A*C A) from (hB.mul hD).mul hC),
      ← hA.lintegral_comp hB,← hA.lintegral_comp hD,← hA.lintegral_comp hC]
    simp_rw [hBE,hDE,hCE]
    exact lintegral_pi_three_observables (entryLaw W) EB ED EC hBD hBC hDC f d f hf hd hf
  have hM1 : MeasurePreserving (fun A ↦ openGapInternalMatrix g A b) μ (openMatrixLaw W (g b)) :=
    ⟨hM,openMatrixLaw_map_gapInternal W g b⟩
  calc
    _ ≤ ∫⁻ A, B A*D A*C A ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_openMatrixLaw_supported W (openGapCells g)] with A hA'
      let T := shiftedBandMatrix A z
      rw [openForwardBlock_gapCompressed_nonempty g T (openPathSupportedMatrix_shift A hA' z) e he]
      have hB' : openGapForwardEntrance g T e he=extractBlock A κ ι := by
        change extractBlock T κ ι=extractBlock A κ ι
        exact extractBlock_shiftedBandMatrix_of_ne A z (openGapKept_ne_interior g b b u)
      have hC' : openGapForwardExit g T e he=extractBlock A ι' κ' := by
        change extractBlock T ι' κ'=extractBlock A ι' κ'
        exact extractBlock_shiftedBandMatrix_of_ne A z (openGapKept_ne_interior g c b v).symm
      have hD' : openGapInternalMatrix g T b=shiftedBandMatrix (openGapInternalMatrix g A b) z := by
        unfold openGapInternalMatrix T
        rw [openGapInternalSite_eq_interval,submatrix_shiftedBandMatrix]
        rfl
      have hCorner : squareMassPower p (openGapForwardInternal g T e he)=D A := by
        unfold D J openGapForwardInternal
        rw [hD']
      simp only [squareMassPower,matrixSquareMass_neg]
      change squareMassPower p (openGapForwardEntrance g T e he * openGapForwardInternal g T e he *
        openGapForwardExit g T e he) ≤ _
      refine (squareMassPower_mul_le hp _ _).trans (mul_le_mul_of_nonneg_right (squareMassPower_mul_le hp _ _) zero_le) |>.trans_eq ?_
      rw [hB',hC',hCorner]
    _ = _ := hProd
    _ ≤ _ := by
      have hD' : (∫⁻ A, D A ∂μ) = openEndpointMoment W (g b) he z p := hM1.lintegral_comp hJ
      rw [hD']
      gcongr
      · rw [lintegral_openJoiningSquareMassPower_eq_dense hIn p]
        exact hDense
      · rw [lintegral_openJoiningSquareMassPower_eq_dense hOut p]
        exact hDense

theorem lintegral_openGapBond_empty_le (g : Fin (n+1) → ℕ) (hW : 0<W) (e : Fin n)
    (he : g e.castSucc=0) (z : ℂ) {p : ℝ} (hp : 0≤p) (hp' : p≤1) :
    (∫⁻ A, squareMassPower p (openForwardBlock (openGapCompressed g (shiftedBandMatrix A z)) e)
      ∂openMatrixLaw W (openGapCells g)) ≤ ENNReal.ofReal (2*(W : ℝ)) :=
  lintegral_openGapBond_empty_le_of_bound g e he z p _ (lintegral_denseJoiningBond_le hW hp hp')

theorem lintegral_openGapBond_nonempty_le (g : Fin (n+1) → ℕ) (hW : 0<W) (e : Fin n)
    (he : 0<g e.castSucc) (z : ℂ) {p : ℝ} (hp : 0≤p) (hp' : p≤1) :
    (∫⁻ A, squareMassPower p (openForwardBlock (openGapCompressed g (shiftedBandMatrix A z)) e)
      ∂openMatrixLaw W (openGapCells g)) ≤
      ENNReal.ofReal (2*(W : ℝ))*openEndpointMoment W (g e.castSucc) he z p*
        ENNReal.ofReal (2*(W : ℝ)) :=
  lintegral_openGapBond_nonempty_le_of_bound g e he z hp _ (lintegral_denseJoiningBond_le hW hp hp')

end NHBandPoisson
