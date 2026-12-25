module

public import NHBandPoisson.SchurFlagRingHaarCoarea
public import NHBandPoisson.SchurFlagSpatialRegressionShift
public import NHBandPoisson.CrossoverArcOrdinarySchurLikelihood

/-! The joint Schur flag formula for a Gaussian ring band with a spatial
diagonal potential. The matrix can be retained in the test. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {W L n k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "I" => Site W L
local notation "M" => BandMatrix W L
local notation "A" => Matrix (Fin k) (Fin k) ℂ
local notation "V" => Matrix R (Fin k) ℂ
local notation "Z" => Fin k → ℂ
local notation "P" => FlagLowerEntry k → ℂ
local notation "E" => SchurFlagChartCoordinates k m
local notation "U" => ComplexUnitary R

set_option maxHeartbeats 2500000 in
theorem lintegral_ringOrderedSpectrumMatrix_eq_haarSchurRegression
    (h : L * W = n + 1) (hkm : k + m = n + 1) (hW : 0 < W) (hk : k ≤ W)
    (g : Z × M → ℝ≥0∞) (hg : Measurable g) :
    let d := schurFlagRingLayout h hkm
    let S := schurFlagReindexedRingSupport d
    let q := schurFlagRingPivots d hk
    let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
    let w (p : (V × Z) × Matrix R R ℂ) := g (p.1.2, p.2.submatrix d.symm d.symm)
    (∫⁻ X : M, ∑ e : Fin k ↪ BandEigenvalueIndex W L,
      g (orderedEigenvalues X ∘ e, X) ∂matrixLaw W L) =
      ENNReal.ofReal (schurFlagReferenceVolumeFactor (k + m) k) *
        ∫⁻ u : U, (∫⁻ z : Z, ∫⁻ v : P, schurFlagHaarRegressedMatrixWeight S q σ w u z v)
          ∂complexUnitaryHaar R := by
  intro d S q σ w
  let H (X : M) := ∑ e : Fin k ↪ BandEigenvalueIndex W L, g (orderedEigenvalues X ∘ e, X)
  have hH : Measurable H := Finset.measurable_fun_sum _ fun e _ ↦ hg.comp
    ((Measurable.of_eval fun i ↦ measurable_orderedEigenvalues.eval (a := e i)).prodMk measurable_id)
  have hw : Measurable w := hg.comp
    ((measurable_snd.comp measurable_fst).prodMk
      ((continuous_id.matrix_submatrix d.symm d.symm).measurable.comp measurable_snd))
  let G (p : E × Matrix R R ℂ) := w ((schurFlagLocalFrame p.1, schurFlagChartEigenvalues p.1), p.2)
  have hG : Measurable G := hw.comp
    (((continuous_schurFlagLocalFrame.measurable.prodMk measurable_schurFlagChartEigenvalues).comp
      measurable_fst).prodMk measurable_snd)
  have hMatch : ∀ᵐ X ∂matrixLaw W L,
      (∑' x : SchurFlagInvariantPoints (X.submatrix d d), G (x.val, X.submatrix d d)) = H X := by
    filter_upwards [sum_ringSchurFlags_ae h hkm hW hk] with X hX
    have hUndo : (X.submatrix d d).submatrix d.symm d.symm = X := by
      rw [Matrix.submatrix_submatrix]
      simp
    simp only [G, w, hUndo]
    exact hX.2.2 (fun z ↦ g (z, X))
  have hAffine := lintegral_bandMatrix_eq_affineSchur_of_matrixFibreWeight h hkm hW hk H hH G hG hMatch
  have hRank := lintegral_affineSchur_matrixFibreWeight_eq_rankSet h hkm hW hk G hG
  have hReg := lintegral_affineSchurRank_eq_matrixRegression h hkm hW hk G hG
  have hHaar := lintegral_affineSchurMatrixRegression_eq_haar_of_invariant S q hW w hw
    (fun _ _ _ _ _ _ ↦ rfl)
  exact ((hAffine.trans hRank).trans hReg).trans hHaar

theorem lintegral_matrixLaw_add_diagonal (hW : 0 < W) (δ : I → ℂ)
    (F : M → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X, F (X + Matrix.diagonal δ) ∂matrixLaw W L) =
      ∫⁻ X, crossoverArcOrdinaryPinLikelihood δ X * F X ∂matrixLaw W L := by
  let e := crossoverArcDiagonalSampleOffset δ
  let ν := sampleLaw W L
  let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
  let G (x : DirectedEntry W L → ℂ) := F (assemble x)
  let K (x : DirectedEntry W L → ℂ) := ∏ j, circularGaussianShiftLikelihood σ (-e j) (x j)
  have hAs : Measurable (assemble (W := W) (ℓ := L)) := (continuous_assemble W L).measurable
  have hG : Measurable G := hF.comp hAs
  have hK : Measurable K := Finset.measurable_fun_prod _ fun j _ ↦
    (measurable_circularGaussianShiftLikelihood σ (-e j)).comp (measurable_pi_apply j)
  have hAdd : Measurable (fun x : DirectedEntry W L → ℂ ↦ x + e) := measurable_id.add measurable_const
  have hσ : 0 < σ := by
    have hW' : (0 : ℝ≥0) < W := by exact_mod_cast hW
    exact inv_pos.mpr (by positivity)
  have hMap : ν.map (fun x ↦ x + e) = ν.withDensity K := by
    unfold ν sampleLaw
    simp_rw [entryLaw_eq_circularGaussian]
    have he (x : DirectedEntry W L → ℂ) : x - (-e) = x + e := sub_neg_eq_add _ _
    simpa only [he, Pi.neg_apply] using map_pi_circularGaussian_sub_eq_withDensity hσ (-e)
  have hLik : Measurable (fun X : M ↦ crossoverArcOrdinaryPinLikelihood δ X) :=
    measurable_crossoverArcOrdinaryPinLikelihood (fun _ : M ↦ δ) id (fun _ ↦ measurable_const) measurable_id
  have hShift : Measurable (fun X : M ↦ X + Matrix.diagonal δ) :=
    (continuous_id.add continuous_const).measurable
  have hFShift : Measurable (fun X : M ↦ F (X + Matrix.diagonal δ)) := hF.comp hShift
  have hLikF : Measurable (fun X : M ↦ crossoverArcOrdinaryPinLikelihood δ X * F X) := hLik.mul hF
  unfold matrixLaw
  rw [lintegral_map hFShift hAs, lintegral_map hLikF hAs]
  simp_rw [← assemble_add_crossoverArcDiagonalSampleOffset]
  change (∫⁻ x, G (x + e) ∂ν) = ∫⁻ x, crossoverArcOrdinaryPinLikelihood δ (assemble x) * G x ∂ν
  rw [← lintegral_map hG hAdd, hMap, lintegral_withDensity_eq_lintegral_mul _ hK hG]
  apply lintegral_congr
  intro x
  have hAssemble (j : DirectedEntry W L) : assemble x j.val.1 j.val.2 = x j := by
    simp [assemble, j.property]
  simp only [K, crossoverArcOrdinaryPinLikelihood, hAssemble]
  rfl

section SpatialFrame

variable (d : (Fin k ⊕ Fin m) ≃ Site W L)
variable (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
local notation "S" => schurFlagReindexedRingSupport d

def schurFlagRingSpatialRowTargets (Q : V) (a : Fin L → A) : V :=
  fun r ↦ (Q * a (d r).1) r

def schurFlagRingShiftedSpectralMatrices (B : A) (δ : Fin L → ℂ) : Fin L → A :=
  fun i ↦ B - δ i • (1 : A)

theorem schurFlagRingSpatialRowTargets_shift (Q : V) (B : A) (δ : Fin L → ℂ) :
    schurFlagRingSpatialRowTargets d Q (schurFlagRingShiftedSpectralMatrices B δ) =
      Q * B + Matrix.diagonal (fun r : R ↦ -δ (d r).1) * Q := by
  ext r j
  change (Q * (B - δ (d r).1 • (1 : A))) r j = _
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_apply, Matrix.add_apply,
    Matrix.diagonal_mul]
  simp [sub_eq_add_neg]

private theorem splitAmbientNoise_reassembled (y : SchurFlagSplitRows S q) :
    schurFlagSplitAmbientNoise S q (schurFlagSplitRowsMatrix S q y) = y := by
  funext r j
  let e := schurFlagSupportedRowEquiv S q r
  have hy := congrFun (schurFlagSplitRowsMatrix_eq_rowInsertion S q y r) (e j).val
  change schurFlagSplitRowsMatrix S q y r (e j).val = y r j
  rw [hy, Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · simp [schurFlagRowInsertion, e]
  · intro l _ hl
    have hne : (e j).val ≠ (e l).val := fun h ↦ hl (e.injective (Subtype.ext h.symm))
    change (if (e j).val = (e l).val then 1 else 0) * y r l = 0
    simp [hne]
  · simp

def schurFlagRingSpatialHaarWeight
    (σ : ℝ≥0) (δ : Fin L → ℂ) (g : Z × M → ℝ≥0∞) (u : U) (z : Z) (v : P) : ℝ≥0∞ :=
  let Q := schurFlagUnitaryColumns u
  let a := schurFlagRingShiftedSpectralMatrices (schurFlagUpperOfSpectral z v) δ
  let c := schurFlagRingSpatialRowTargets d Q a
  let Δ := Matrix.diagonal (fun r : R ↦ δ (d r).1)
  ENNReal.ofReal (‖(Matrix.vandermonde z).det‖ ^ 2) *
    (schurFlagRingSpatialConstraintDensity d q σ Q a *
      ∫⁻ x, let X := schurFlagSpatialRegressionMatrix S q Q c x + Δ
        schurFlagUnitaryComplementDetWeight u z X * g (z, X.submatrix d.symm d.symm)
        ∂schurFlagRegressionSampleLaw S q σ)

set_option maxHeartbeats 4500000 in
theorem schurFlagHaarRegressedMatrixWeight_eq_ringSpatialHaarWeight
    (hW : 0 < W) (δ : Fin L → ℂ) (g : Z × M → ℝ≥0∞) (hg : Measurable g)
    (u : U) (z : Z) (v : P)
    (hu : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q)
      (schurFlagUnitaryColumns u) r).det ≠ 0) :
    let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
    let w (p : (V × Z) × Matrix R R ℂ) :=
      crossoverArcOrdinaryPinLikelihood (fun i : I ↦ δ i.1) (p.2.submatrix d.symm d.symm) *
        g (p.1.2, p.2.submatrix d.symm d.symm)
    schurFlagHaarRegressedMatrixWeight S q σ w u z v = schurFlagRingSpatialHaarWeight d q σ δ g u z v := by
  intro σ w
  let Q := schurFlagUnitaryColumns u
  let B := schurFlagUpperOfSpectral z v
  let a := schurFlagRingShiftedSpectralMatrices B δ
  let c := schurFlagRingSpatialRowTargets d Q a
  let Δ := Matrix.diagonal (fun r : R ↦ δ (d r).1)
  let Δ' := Matrix.diagonal (fun r : R ↦ -δ (d r).1)
  let Y := SchurFlagSplitRows S q
  let X := schurFlagSplitRowsMatrix S q
  let y := schurFlagSplitAmbientNoise S q Δ'
  let ν := schurFlagRegressionSampleLaw S q σ
  let F₀ (M₀ : Matrix R R ℂ) :=
    schurFlagUnitaryComplementDetWeight u z M₀ * g (z, M₀.submatrix d.symm d.symm)
  let F (M₀ : Matrix R R ℂ) := F₀ (M₀ + Δ)
  let K := schurFlagRegressionShiftLikelihood S q σ y
  have hσ : 0 < σ := by
    have hW' : (0 : ℝ≥0) < W := by exact_mod_cast hW
    exact inv_pos.mpr (by positivity)
  have hΔ : Δ' = -Δ := by simp [Δ, Δ']
  have hy : X y = Δ' := by
    apply schurFlagSplitRowsMatrix_ambientNoise
    intro i j hij
    apply Matrix.diagonal_apply_ne
    rintro rfl
    exact hij (Or.inl rfl)
  have hDet : Measurable (schurFlagUnitaryComplementDetWeight u z) := by
    let D (M₀ : Matrix R R ℂ) := (u.valᴴ * M₀ * u.val).toBlocks₂₂
    have hD : Continuous D :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_submatrix _ _
    have hP : Continuous (fun M₀ : Matrix R R ℂ ↦
        ∏ j : Fin k, ‖(D M₀ - z j • (1 : Matrix (Fin m) (Fin m) ℂ)).det‖ ^ 2) := by
      apply continuous_finsetProd
      intro j _
      exact ((hD.sub continuous_const).matrix_det.norm).pow 2
    exact ENNReal.measurable_ofReal.comp hP.measurable
  have hTest : Measurable (fun M₀ : Matrix R R ℂ ↦ g (z, M₀.submatrix d.symm d.symm)) := by
    have hSub : Measurable (fun M₀ : Matrix R R ℂ ↦ M₀.submatrix d.symm d.symm) :=
      (continuous_id.matrix_submatrix d.symm d.symm).measurable
    exact hg.comp (measurable_const.prodMk hSub)
  have hF₀ : Measurable F₀ := hDet.mul hTest
  have hF : Measurable F := hF₀.comp (continuous_id.add continuous_const).measurable
  have hK : Measurable K := measurable_schurFlagRegressionShiftLikelihood S q σ y
  let f := schurFlagIntrinsicRegressionMap S q (Q, B)
  have hf : Measurable f := (measurable_schurFlagIntrinsicRegressionMap S q).comp
    (measurable_const.prodMk measurable_id)
  have hLaw : schurFlagRowRegression S q (σ := σ) Q B = ν.map f :=
    schurFlagRowRegression_eq_intrinsic S q σ Q B hu
  have hK_eq (x : Y) :
      crossoverArcOrdinaryPinLikelihood (fun i : I ↦ δ i.1) ((X x).submatrix d.symm d.symm) = K x := by
    rw [crossoverArcOrdinaryPinLikelihood_eq_schurSplit, splitAmbientNoise_reassembled]
  have hDensity :
      schurFlagRowConstraintDensity S q σ Q B = schurFlagSpatialRowTargetDensity S q σ Q (Q * B) := rfl
  have hDensity' : schurFlagRingSpatialConstraintDensity d q σ Q a =
      schurFlagSpatialRowTargetDensity S q σ Q c := rfl
  have hCore :
      (∫⁻ x, schurFlagUnitaryComplementDetWeight u z (X x) * w ((Q, z), X x)
        ∂schurFlagRowRegression S q (σ := σ) Q B) = ∫⁻ x, K (f x) * F₀ (X (f x)) ∂ν := by
    have hIntegrand (x : Y) :
        schurFlagUnitaryComplementDetWeight u z (X x) * w ((Q, z), X x) = K x * F₀ (X x) := by
      unfold w F₀
      rw [hK_eq]
      ac_rfl
    simp_rw [hIntegrand, hLaw]
    have hTest : Measurable (fun x : Y ↦ K x * F₀ (X x)) :=
      hK.mul (hF₀.comp (measurable_schurFlagSplitRowsMatrix S q))
    exact lintegral_map hTest hf
  have hShift := lintegral_schurFlagSpatialRegression_noncentralShift S q hσ Q (Q * B) y hu F hF
  dsimp only at hShift
  let source := Q * B + X y * Q
  change (∫⁻ x, schurFlagSpatialRowTargetDensity S q σ Q (Q * B) *
      (K (f x) * F (X (f x) + X y)) ∂ν) = schurFlagSpatialRowTargetDensity S q σ Q source *
      ∫⁻ x, F (schurFlagSpatialRegressionMatrix S q Q source x) ∂ν at hShift
  have hSource : source = c := by
    change Q * B + X y * Q = c
    rw [hy]
    exact (schurFlagRingSpatialRowTargets_shift d Q B δ).symm
  rw [hy, hSource] at hShift
  have hUndo (x : Y) : F (X (f x) + Δ') = F₀ (X (f x)) := by
    unfold F
    rw [hΔ, neg_add_cancel_right]
  simp_rw [hUndo] at hShift
  have hWeightedTest : Measurable (fun x : Y ↦ K (f x) * F₀ (X (f x))) :=
    (hK.comp hf).mul (hF₀.comp ((measurable_schurFlagSplitRowsMatrix S q).comp hf))
  rw [lintegral_const_mul _ hWeightedTest] at hShift
  unfold schurFlagHaarRegressedMatrixWeight schurFlagRingSpatialHaarWeight
  change ENNReal.ofReal (‖(Matrix.vandermonde z).det‖ ^ 2) *
    (schurFlagRowConstraintDensity S q σ Q B * _) =
      ENNReal.ofReal (‖(Matrix.vandermonde z).det‖ ^ 2) *
        (schurFlagRingSpatialConstraintDensity d q σ Q a * _)
  rw [hCore, hDensity, hDensity']
  exact congrArg (ENNReal.ofReal (‖(Matrix.vandermonde z).det‖ ^ 2) * ·) hShift

end SpatialFrame

set_option maxHeartbeats 3500000 in
/-- Ordered spectral tuples of a ring band with a deterministic blockwise
scalar shift have a Haar Schur formula with spatial Gaussian regression. -/
theorem lintegral_ringShiftedOrderedSpectrumMatrix_eq_spatialHaarSchurRegression
    (h : L * W = n + 1) (hkm : k + m = n + 1) (hW : 0 < W) (hk : k ≤ W)
    (δ : Fin L → ℂ) (g : Z × M → ℝ≥0∞) (hg : Measurable g) :
    let d := schurFlagRingLayout h hkm
    let q := schurFlagRingPivots d hk
    let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
    let B (X : M) := X + Matrix.diagonal (fun i : I ↦ δ i.1)
    (∫⁻ X : M, ∑ e : Fin k ↪ BandEigenvalueIndex W L,
      g (orderedEigenvalues (B X) ∘ e, B X) ∂matrixLaw W L) =
      ENNReal.ofReal (schurFlagReferenceVolumeFactor (k + m) k) *
        ∫⁻ u : U, (∫⁻ z : Z, ∫⁻ v : P, schurFlagRingSpatialHaarWeight d q σ δ g u z v)
          ∂complexUnitaryHaar R := by
  intro d q σ B
  let S := schurFlagReindexedRingSupport d
  let f (X : M) := ∑ e : Fin k ↪ BandEigenvalueIndex W L, g (orderedEigenvalues X ∘ e, X)
  let δ₀ (i : I) := δ i.1
  let K := crossoverArcOrdinaryPinLikelihood δ₀
  let G (p : Z × M) := K p.2 * g p
  have hf : Measurable f := Finset.measurable_fun_sum _ fun e _ ↦ hg.comp
    ((Measurable.of_eval fun i ↦ measurable_orderedEigenvalues.eval (a := e i)).prodMk measurable_id)
  have hK : Measurable K := measurable_crossoverArcOrdinaryPinLikelihood
    (fun _ : M ↦ δ₀) id (fun _ ↦ measurable_const) measurable_id
  have hG : Measurable G := (hK.comp measurable_snd).mul hg
  change (∫⁻ X, f (B X) ∂matrixLaw W L) = _
  rw [lintegral_matrixLaw_add_diagonal hW δ₀ f hf]
  have hTilt : (∫⁻ X, K X * f X ∂matrixLaw W L) = ∫⁻ X,
      ∑ e : Fin k ↪ BandEigenvalueIndex W L, G (orderedEigenvalues X ∘ e, X) ∂matrixLaw W L := by
    simp only [f, G, Finset.mul_sum]
  rw [hTilt, lintegral_ringOrderedSpectrumMatrix_eq_haarSchurRegression h hkm hW hk G hG]
  apply congrArg (ENNReal.ofReal (schurFlagReferenceVolumeFactor (k + m) k) * ·)
  apply lintegral_congr_ae
  filter_upwards [ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding S q)] with u hu
  apply lintegral_congr
  intro z
  apply lintegral_congr
  intro v
  exact schurFlagHaarRegressedMatrixWeight_eq_ringSpatialHaarWeight d q hW δ g hg u z v hu

theorem lintegral_ringShiftedSpectralFactorialIntensity_eq_spatialHaarSchurRegression
    (h : L * W = n + 1) (hkm : k + m = n + 1) (hW : 0 < W) (hk : k ≤ W)
    (δ : Fin L → ℂ) (g : Z → ℝ≥0∞) (hg : Measurable g) :
    let d := schurFlagRingLayout h hkm
    let q := schurFlagRingPivots d hk
    let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
    let μ := (matrixLaw W L).map (fun X : M ↦ X + Matrix.diagonal (fun i : I ↦ δ i.1))
    (∫⁻ z, g z ∂bandSpectralFactorialIntensity μ k 1 0) =
      ENNReal.ofReal (schurFlagReferenceVolumeFactor (k + m) k) *
        ∫⁻ u : U, (∫⁻ z : Z, ∫⁻ v : P, schurFlagRingSpatialHaarWeight d q σ δ
          (g ∘ Prod.fst) u z v) ∂complexUnitaryHaar R := by
  intro d q σ μ
  let B (X : M) := X + Matrix.diagonal (fun i : I ↦ δ i.1)
  let f (X : M) := ∑ e : Fin k ↪ BandEigenvalueIndex W L, g (orderedEigenvalues X ∘ e)
  have hf : Measurable f := Finset.measurable_fun_sum _ fun e _ ↦ hg.comp
    (Measurable.of_eval fun i ↦ measurable_orderedEigenvalues.eval (a := e i))
  have hB : Measurable B := (continuous_id.add continuous_const).measurable
  rw [lintegral_bandSpectralFactorialIntensity _ _ _ hg]
  simp only [Complex.ofReal_one, one_mul, sub_zero]
  change (∫⁻ X, f X ∂(matrixLaw W L).map B) = _
  rw [lintegral_map hf hB]
  exact lintegral_ringShiftedOrderedSpectrumMatrix_eq_spatialHaarSchurRegression h hkm hW hk
    δ (g ∘ Prod.fst) (hg.comp measurable_fst)

end NHBandPoisson
