module

public import NHBandPoisson.SchurFlagRingCoarea
public import NHBandPoisson.SchurFlagCoareaRankSet

/-! The global affine coarea formula with the free entries unrestricted. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure
open scoped Matrix.Norms.Elementwise ENNReal

namespace NHBandPoisson

variable {W L n k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "E" => SchurFlagChartCoordinates k m

theorem lintegral_affineSchur_matrixFibreWeight_eq_rankSet
    (h : L*W = n+1) (hkm : k+m = n+1) (hW : 0 < W) (hk : k ≤ W)
    (G : E × Matrix R R ℂ → ℝ≥0∞) (hG : Measurable G) :
    let d := schurFlagRingLayout h hkm
    let S := schurFlagReindexedRingSupport d
    let q := schurFlagRingPivots d hk
    let a := schurFlagSupportedPivotEmbedding S q
    let B := schurFlagFreeMatrix S q
    let s := schurFlagRegularParameterSet a 1 B 0
    (∫⁻ z : E × SchurFlagFreeRows S q in s,
        ENNReal.ofReal (schurFlagLocalJacobianWeight a 1 (B z.2) 0 z.1) *
          schurFlagSplitDensity S q W (schurFlagAnchoredPivot a 1 (B z.2) 0 z.1,z.2) * G (z.1,schurFlagPivotCompletedMatrix a 1 (B z.2) 0 z.1)) =
      ∫⁻ z : E × SchurFlagFreeRows S q in schurFlagPivotRankSet a 1,
        ENNReal.ofReal (schurFlagLocalJacobianWeight a 1 (B z.2) 0 z.1) *
          schurFlagSplitDensity S q W (schurFlagAnchoredPivot a 1 (B z.2) 0 z.1,z.2) *
          G (z.1,schurFlagPivotCompletedMatrix a 1 (B z.2) 0 z.1) := by
  intro d S q a B s
  let μ := (volume : Measure (E × SchurFlagFreeRows S q))
  let _ : IsAddHaarMeasure μ := Measure.prod.instIsAddHaarMeasure
    (volume : Measure E) (volume : Measure (SchurFlagFreeRows S q))
  have hS : ∀ᵐ y ∂μ.withDensity (schurFlagSplitDensity S q W),
      (B y.2 + schurFlagInsertPivots a ((schurFlagPivotCoordinates k m).symm y.1)).charpoly.Separable := by
    change ∀ᵐ y ∂μ.withDensity (schurFlagSplitDensity S q W), (schurFlagSplitMatrix S q y).charpoly.Separable
    rw [← schurFlagSplitLaw_eq_withDensity S q hW]
    have hRe : Measurable (fun X : BandMatrix W L ↦ X.submatrix d d) :=
      (continuous_id.matrix_submatrix _ _).measurable
    have hGeneric : ∀ᵐ Y ∂(matrixLaw W L).map (fun X ↦ X.submatrix d d), Y.charpoly.Separable := by
      rw [ae_map_iff hRe.aemeasurable measurableSet_charpoly_separable]
      filter_upwards [sum_ringSchurFlags_ae h hkm hW hk] with X hX
      exact hX.1
    rw [map_matrixLaw_schurFlagSplit d q] at hGeneric
    exact ae_of_ae_map (measurable_schurFlagSplitMatrix S q).aemeasurable hGeneric
  let g (z : E × SchurFlagFreeRows S q) :=
    G (z.1,schurFlagSplitMatrix S q (schurFlagAnchoredPivot a 1 (B z.2) 0 z.1,z.2))
  have hg : Measurable g := hG.comp (measurable_fst.prodMk
    ((measurable_schurFlagSplitMatrix S q).comp
      ((measurable_schurFlagParameterPivot a 1 B 0).prodMk measurable_snd)))
  exact (schurFlagLIntegral_rankSet_eq_regularSet μ a 1 B 0 (fun _ _ _ ↦ rfl) (by simp)
      (schurFlagSplitDensity S q W) g
      (measurable_schurFlagSplitDensity S q W) hg hS).symm

theorem lintegral_affineSchur_eq_rankSet
    (h : L*W = n+1) (hkm : k+m = n+1) (hW : 0 < W) (hk : k ≤ W)
    (G : E → ℝ≥0∞) (hG : Measurable G) :
    let d := schurFlagRingLayout h hkm
    let S := schurFlagReindexedRingSupport d
    let q := schurFlagRingPivots d hk
    let a := schurFlagSupportedPivotEmbedding S q
    let B := schurFlagFreeMatrix S q
    let s := schurFlagRegularParameterSet a 1 B 0
    (∫⁻ z : E × SchurFlagFreeRows S q in s,
        ENNReal.ofReal (schurFlagLocalJacobianWeight a 1 (B z.2) 0 z.1) *
          schurFlagSplitDensity S q W (schurFlagAnchoredPivot a 1 (B z.2) 0 z.1,z.2) * G z.1) =
      ∫⁻ z : E × SchurFlagFreeRows S q in schurFlagPivotRankSet a 1,
        ENNReal.ofReal (schurFlagLocalJacobianWeight a 1 (B z.2) 0 z.1) *
          schurFlagSplitDensity S q W (schurFlagAnchoredPivot a 1 (B z.2) 0 z.1,z.2) *
          G z.1 := by
  exact lintegral_affineSchur_matrixFibreWeight_eq_rankSet h hkm hW hk
    (G ∘ Prod.fst) (hG.comp measurable_fst)

theorem lintegral_bandSpectralFactorialIntensity_eq_affineSchurRank
    (h : L*W = n+1) (hkm : k+m = n+1) (hW : 0 < W) (hk : k ≤ W)
    (g : (Fin k → ℂ) → ℝ≥0∞) (hg : Measurable g) :
    let d := schurFlagRingLayout h hkm
    let S := schurFlagReindexedRingSupport d
    let q := schurFlagRingPivots d hk
    let a := schurFlagSupportedPivotEmbedding S q
    let B := schurFlagFreeMatrix S q
    (∫⁻ v, g v ∂bandSpectralFactorialIntensity (matrixLaw W L) k 1 0) =
      ∫⁻ z : E × SchurFlagFreeRows S q in schurFlagPivotRankSet a 1,
        ENNReal.ofReal (schurFlagLocalJacobianWeight a 1 (B z.2) 0 z.1) *
          schurFlagSplitDensity S q W (schurFlagAnchoredPivot a 1 (B z.2) 0 z.1,z.2) *
          g (schurFlagChartEigenvalues z.1) :=
  (lintegral_bandSpectralFactorialIntensity_eq_affineSchur h hkm hW hk g hg).trans
    (lintegral_affineSchur_eq_rankSet h hkm hW hk _ (hg.comp measurable_schurFlagChartEigenvalues))

end NHBandPoisson
