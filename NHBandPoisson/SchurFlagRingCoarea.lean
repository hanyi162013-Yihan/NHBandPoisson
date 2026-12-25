module

public import NHBandPoisson.SchurFlagRingCounting
public import NHBandPoisson.SchurFlagSplitFibres

/-! Global coarea for the factorial intensity in the normalized affine
Schur chart of the periodic Gaussian band. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped Matrix.Norms.Elementwise ENNReal BigOperators

namespace NHBandPoisson

variable {W L n k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "E" => SchurFlagChartCoordinates k m

theorem measurable_schurFlagChartEigenvalues :
    Measurable (schurFlagChartEigenvalues (k := k) (m := m)) := by
  apply Measurable.of_eval
  intro j
  exact (((Matrix.entryLinearMap ℂ ℂ j j).comp
    (schurFlagUpperDirection k m)).toContinuousLinearMap.continuous.measurable)

set_option maxHeartbeats 3000000 in
/-- Transfer a measurable joint test of the affine flag chart and
the matrix to the band integral through its weighted fibre count. -/
theorem lintegral_bandMatrix_eq_affineSchur_of_matrixFibreWeight
    (h : L*W = n+1) (hkm : k+m = n+1) (hW : 0 < W) (hk : k ≤ W)
    (H : BandMatrix W L → ℝ≥0∞) (hH : Measurable H)
    (G : E × Matrix R R ℂ → ℝ≥0∞) (hG : Measurable G)
    (hMatch : ∀ᵐ X ∂matrixLaw W L,
      (∑' x : SchurFlagInvariantPoints (X.submatrix (schurFlagRingLayout h hkm) (schurFlagRingLayout h hkm)),
        G (x.val,X.submatrix (schurFlagRingLayout h hkm) (schurFlagRingLayout h hkm))) = H X) :
    let d := schurFlagRingLayout h hkm
    let S := schurFlagReindexedRingSupport d
    let q := schurFlagRingPivots d hk
    let a := schurFlagSupportedPivotEmbedding S q
    let B := schurFlagFreeMatrix S q
    let s := schurFlagRegularParameterSet a 1 B 0
    (∫⁻ X, H X ∂matrixLaw W L) =
      ∫⁻ z : E × SchurFlagFreeRows S q in s,
        ENNReal.ofReal (schurFlagLocalJacobianWeight a 1 (B z.2) 0 z.1) *
          schurFlagSplitDensity S q W (schurFlagAnchoredPivot a 1 (B z.2) 0 z.1,z.2) *
          G (z.1,schurFlagPivotCompletedMatrix a 1 (B z.2) 0 z.1) := by
  intro d S q a B s
  let assemble := schurFlagSplitMatrix S q
  let reindex (X : BandMatrix W L) := X.submatrix d d
  let undo (Y : Matrix R R ℂ) := Y.submatrix d.symm d.symm
  have hUndo (X : BandMatrix W L) : undo (reindex X) = X := by
    unfold undo reindex
    rw [Matrix.submatrix_submatrix]
    simp
  have hRe : MeasurableEmbedding reindex := by
    let e : BandMatrix W L ≃ᵐ Matrix R R ℂ :=
      { toFun := reindex
        invFun := undo
        left_inv := hUndo
        right_inv := fun Y ↦ by
          unfold undo reindex
          rw [Matrix.submatrix_submatrix]
          simp
        measurable_toFun := (continuous_id.matrix_submatrix _ _).measurable
        measurable_invFun := (continuous_id.matrix_submatrix _ _).measurable }
    exact e.measurableEmbedding
  let H₁ := H ∘ undo
  have hH₁ : Measurable H₁ := hH.comp (continuous_id.matrix_submatrix _ _).measurable
  have hLaw : (matrixLaw W L).map reindex = (schurFlagSplitLaw S q W).map assemble :=
    map_matrixLaw_schurFlagSplit d q
  have hGeneric : ∀ᵐ Y ∂(matrixLaw W L).map reindex, Y.charpoly.Separable ∧
      (∀ x : SchurFlagInvariantPoints Y, ∀ r,
        (schurFlagRowPivotBlock a (schurFlagLocalFrame x.val) r).det ≠ 0) ∧
      (∑' x : SchurFlagInvariantPoints Y, G (x.val,Y)) = H₁ Y := by
    rw [hRe.ae_map_iff]
    filter_upwards [sum_ringSchurFlags_ae h hkm hW hk,hMatch] with X hX hm
    refine ⟨hX.1,hX.2.1,?_⟩
    simpa only [H₁,Function.comp_apply,hUndo] using hm
  rw [hLaw] at hGeneric
  have hAE := ae_of_ae_map (measurable_schurFlagSplitMatrix S q).aemeasurable hGeneric
  let w (y : E × SchurFlagFreeRows S q) := ∑' x : {x : E | (x,y.2) ∈ s ∧
      schurFlagAnchoredPivot a 1 (B y.2) 0 x = y.1}, G (x.val,assemble y)
  have hWeight : w =ᵐ[schurFlagSplitLaw S q W] (H₁ ∘ assemble) := by
    filter_upwards [hAE] with y hy
    exact (tsum_schurFlagSplitFiber_eq S q y hy.1 hy.2.1 (fun x ↦ G (x,assemble y))).trans hy.2.2
  let g (z : E × SchurFlagFreeRows S q) :=
    G (z.1,assemble (schurFlagAnchoredPivot a 1 (B z.2) 0 z.1,z.2))
  have hWg : Measurable g := hG.comp (measurable_fst.prodMk
    ((measurable_schurFlagSplitMatrix S q).comp
      ((measurable_schurFlagParameterPivot a 1 B 0).prodMk measurable_snd)))
  let _ : IsAddHaarMeasure (volume : Measure (E × SchurFlagFreeRows S q)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure E) (volume : Measure (SchurFlagFreeRows S q))
  have hCoarea := schurFlagWeightedDensityCoarea volume a 1 B 0
    (fun _ _ _ ↦ rfl) (by simp) (schurFlagSplitDensity S q W)
    g
    (measurable_schurFlagSplitDensity S q W) hWg
  have hStart : (∫⁻ X, H X ∂matrixLaw W L) =
      ∫⁻ X, H₁ (reindex X) ∂matrixLaw W L := by
    apply lintegral_congr
    intro X
    simp only [H₁,Function.comp_apply,hUndo]
  rw [hStart,← lintegral_map hH₁ hRe.measurable,hLaw,lintegral_map hH₁
    (measurable_schurFlagSplitMatrix S q)]
  change (∫⁻ y, (H₁ ∘ assemble) y ∂schurFlagSplitLaw S q W) = _
  rw [← lintegral_congr_ae hWeight,schurFlagSplitLaw_eq_withDensity S q hW]
  refine (lintegral_congr ?_).trans hCoarea
  intro y
  apply tsum_congr
  intro x
  unfold g
  rw [x.property.2]

/-- Transfer a measurable test of the affine flag chart to the band
matrix integral when the test's weighted fibre count is specified. -/
theorem lintegral_bandMatrix_eq_affineSchur_of_fibreWeight
    (h : L*W = n+1) (hkm : k+m = n+1) (hW : 0 < W) (hk : k ≤ W)
    (H : BandMatrix W L → ℝ≥0∞) (hH : Measurable H)
    (G : E → ℝ≥0∞) (hG : Measurable G)
    (hMatch : ∀ᵐ X ∂matrixLaw W L,
      (∑' x : SchurFlagInvariantPoints (X.submatrix (schurFlagRingLayout h hkm) (schurFlagRingLayout h hkm)),
        G x.val) = H X) :
    let d := schurFlagRingLayout h hkm
    let S := schurFlagReindexedRingSupport d
    let q := schurFlagRingPivots d hk
    let a := schurFlagSupportedPivotEmbedding S q
    let B := schurFlagFreeMatrix S q
    let s := schurFlagRegularParameterSet a 1 B 0
    (∫⁻ X, H X ∂matrixLaw W L) =
      ∫⁻ z : E × SchurFlagFreeRows S q in s,
        ENNReal.ofReal (schurFlagLocalJacobianWeight a 1 (B z.2) 0 z.1) *
          schurFlagSplitDensity S q W (schurFlagAnchoredPivot a 1 (B z.2) 0 z.1,z.2) *
          G z.1 := by
  exact lintegral_bandMatrix_eq_affineSchur_of_matrixFibreWeight h hkm hW hk H hH
    (G ∘ Prod.fst) (hG.comp measurable_fst) hMatch

/-- The actual Gaussian band factorial intensity equals the globally
integrated affine Schur chart weight. -/
theorem lintegral_bandSpectralFactorialIntensity_eq_affineSchur
    (h : L*W = n+1) (hkm : k+m = n+1) (hW : 0 < W) (hk : k ≤ W)
    (g : (Fin k → ℂ) → ℝ≥0∞) (hg : Measurable g) :
    let d := schurFlagRingLayout h hkm
    let S := schurFlagReindexedRingSupport d
    let q := schurFlagRingPivots d hk
    let a := schurFlagSupportedPivotEmbedding S q
    let B := schurFlagFreeMatrix S q
    let s := schurFlagRegularParameterSet a 1 B 0
    (∫⁻ v, g v ∂bandSpectralFactorialIntensity (matrixLaw W L) k 1 0) =
      ∫⁻ z : E × SchurFlagFreeRows S q in s,
        ENNReal.ofReal (schurFlagLocalJacobianWeight a 1 (B z.2) 0 z.1) *
          schurFlagSplitDensity S q W (schurFlagAnchoredPivot a 1 (B z.2) 0 z.1,z.2) *
          g (schurFlagChartEigenvalues z.1) := by
  intro d S q a B s
  let H (X : BandMatrix W L) := ∑ e : Fin k ↪ BandEigenvalueIndex W L, g (orderedEigenvalues X ∘ e)
  let G := g ∘ schurFlagChartEigenvalues (k:=k) (m:=m)
  have hH : Measurable H := Finset.measurable_fun_sum _ (fun e _ ↦ hg.comp
    (Measurable.of_eval fun j ↦ measurable_orderedEigenvalues.eval (a:=e j)))
  have hG : Measurable G := hg.comp measurable_schurFlagChartEigenvalues
  have hMatch : ∀ᵐ X ∂matrixLaw W L, (∑' x : SchurFlagInvariantPoints (X.submatrix d d), G x.val)=H X := by
    filter_upwards [sum_ringSchurFlags_ae h hkm hW hk] with X hX
    exact hX.2.2 g
  rw [lintegral_bandSpectralFactorialIntensity _ _ _ hg]
  simp only [Complex.ofReal_one,one_mul,sub_zero]
  exact lintegral_bandMatrix_eq_affineSchur_of_fibreWeight h hkm hW hk H hH G hG hMatch

end NHBandPoisson
