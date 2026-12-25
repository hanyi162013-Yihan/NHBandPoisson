module

public import NHBandPoisson.SchurFlagRingCoareaRank
public import NHBandPoisson.SchurFlagGaussianFibre

/-! The global band coarea identity after Gaussian regression in the rows. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped Matrix.Norms.Elementwise NNReal ENNReal BigOperators

namespace NHBandPoisson

variable {W L n k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "E" => SchurFlagChartCoordinates k m

variable (S : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → Prop) [DecidableRel S]
variable (q : SchurFlagSupportedPivots (k := k) S)

def schurFlagSplitRowsMatrix (a : SchurFlagSplitRows S q) : Matrix R R ℂ :=
  schurFlagSplitMatrix S q (schurFlagPivotCoordinates k m (fun r j ↦ a r (.inl j)),
    fun r j ↦ a r (.inr j))

theorem measurable_schurFlagSplitRowsMatrix : Measurable (schurFlagSplitRowsMatrix S q) := by
  have h₁ : Measurable (fun a : SchurFlagSplitRows S q ↦ fun (r : R) (j : Fin k) ↦ a r (.inl j)) :=
    Measurable.of_eval (fun r ↦ Measurable.of_eval (fun j ↦ (measurable_pi_apply _).comp (measurable_pi_apply r)))
  have h₂ : Measurable (fun a : SchurFlagSplitRows S q ↦ fun (r : R) (j : SchurFlagFreeLabel S q r) ↦ a r (.inr j)) :=
    Measurable.of_eval (fun r ↦ Measurable.of_eval (fun j ↦ (measurable_pi_apply _).comp (measurable_pi_apply r)))
  exact (measurable_schurFlagSplitMatrix S q).comp
    (((schurFlagPivotCoordinates k m).toLinearMap.toContinuousLinearMap.continuous.measurable.comp h₁).prodMk h₂)

theorem schurFlagSplitRowsMatrix_graph (x : E) (b : SchurFlagFreeRows S q) :
    schurFlagSplitRowsMatrix S q (schurFlagGaussianGraphRows S q
      (schurFlagLocalFrame x) (schurFlagUpperDirection k m x) b) =
      schurFlagPivotCompletedMatrix (schurFlagSupportedPivotEmbedding S q) 1
        (schurFlagFreeMatrix S q b) 0 x := by
  unfold schurFlagSplitRowsMatrix schurFlagGaussianGraphRows schurFlagSplitMatrix
    schurFlagPivotCompletedMatrix schurFlagAnchoredPivot
  simp only [Sum.elim_inl,Sum.elim_inr,LinearEquiv.symm_apply_apply,Matrix.one_mul,zero_add]

def schurFlagComplementDetWeight (x : E) (X : Matrix R R ℂ) : ℝ≥0∞ :=
  let C := schurFlagChangeFrame x
  let z := schurFlagChartEigenvalues x
  let D := (C⁻¹ * X * C).toBlocks₂₂
  ENNReal.ofReal (∏ j : Fin k, ‖(D - z j • (1 : Matrix (Fin m) (Fin m) ℂ)).det‖ ^ 2)

theorem continuous_schurFlagComplementDetWeightReal (x : E) :
    Continuous (fun X : Matrix R R ℂ ↦
      ∏ j : Fin k, ‖(((schurFlagChangeFrame x)⁻¹ * X * schurFlagChangeFrame x).toBlocks₂₂ -
        schurFlagChartEigenvalues x j • (1 : Matrix (Fin m) (Fin m) ℂ)).det‖ ^ 2) := by
  apply continuous_finsetProd
  intro j _
  have hc : Continuous (fun X : Matrix R R ℂ ↦
      ((schurFlagChangeFrame x)⁻¹ * X * schurFlagChangeFrame x).toBlocks₂₂) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_submatrix _ _
  exact ((hc.sub continuous_const).matrix_det.norm).pow _

theorem measurable_schurFlagComplementDetWeight (x : E) : Measurable (schurFlagComplementDetWeight x) :=
  ENNReal.measurable_ofReal.comp (continuous_schurFlagComplementDetWeightReal x).measurable

def schurFlagFramePivotRankSet (q : R → Fin k ↪ R) : Set E :=
  {x | ∀ r, (schurFlagRowPivotBlock q (schurFlagLocalFrame x) r).det ≠ 0}

theorem measurableSet_schurFlagFramePivotRankSet (q : R → Fin k ↪ R) :
    MeasurableSet (schurFlagFramePivotRankSet (k := k) (m := m) q) := by
  have h := measurableSet_schurFlagPivotRankSet (P := Unit) q 1
  have hh : Measurable (fun x : E ↦ (x,())) := measurable_id.prodMk measurable_const
  have hEq : schurFlagFramePivotRankSet q = (fun x : E ↦ (x,())) ⁻¹' schurFlagPivotRankSet q 1 := by
    ext x
    simp only [schurFlagFramePivotRankSet,schurFlagPivotRankSet,mem_ofPred_eq,mem_preimage,Matrix.one_mul]
  rw [hEq]
  exact h.preimage hh

def schurFlagAffineRegressedMatrixWeight (σ : ℝ≥0) (G : E × Matrix R R ℂ → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  ENNReal.ofReal (‖(Matrix.vandermonde (schurFlagChartEigenvalues x)).det‖ ^ 2) *
    (schurFlagRowConstraintDensity S q σ (schurFlagLocalFrame x) (schurFlagUpperDirection k m x) *
      ∫⁻ y, schurFlagComplementDetWeight x (schurFlagSplitRowsMatrix S q y) *
          G (x,schurFlagSplitRowsMatrix S q y)
        ∂schurFlagRowRegression S q (σ := σ) (schurFlagLocalFrame x) (schurFlagUpperDirection k m x))

def schurFlagAffineRegressedWeight (σ : ℝ≥0) (x : E) : ℝ≥0∞ :=
  ENNReal.ofReal (‖(Matrix.vandermonde (schurFlagChartEigenvalues x)).det‖ ^ 2) *
    (schurFlagRowConstraintDensity S q σ (schurFlagLocalFrame x) (schurFlagUpperDirection k m x) *
      ∫⁻ y, schurFlagComplementDetWeight x (schurFlagSplitRowsMatrix S q y)
        ∂schurFlagRowRegression S q (σ := σ) (schurFlagLocalFrame x) (schurFlagUpperDirection k m x))

private theorem schurFlagAffineRegressedMatrixWeight_one (σ : ℝ≥0) :
    schurFlagAffineRegressedMatrixWeight S q σ (fun _ ↦ 1)=schurFlagAffineRegressedWeight S q σ := by
  funext x
  simp only [schurFlagAffineRegressedMatrixWeight,schurFlagAffineRegressedWeight,mul_one]

set_option maxHeartbeats 2400000 in
theorem schurFlagAffineRegressedMatrixWeight_eq_integral (hW : 0 < W)
    (G : E × Matrix R R ℂ → ℝ≥0∞) (hG : Measurable G) (x : E) :
    let a := schurFlagSupportedPivotEmbedding S q
    let B := schurFlagFreeMatrix S q
    let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
    let s := schurFlagPivotRankSet (P := SchurFlagFreeRows S q) a 1
    let H (z : E × SchurFlagFreeRows S q) :=
      ENNReal.ofReal (schurFlagLocalJacobianWeight a 1 (B z.2) 0 z.1) *
        schurFlagSplitDensity S q W (schurFlagAnchoredPivot a 1 (B z.2) 0 z.1,z.2) *
        G (z.1,schurFlagPivotCompletedMatrix a 1 (B z.2) 0 z.1)
    (∫⁻ b : SchurFlagFreeRows S q, s.indicator H (x,b)) =
      (schurFlagFramePivotRankSet a).indicator (schurFlagAffineRegressedMatrixWeight S q σ G) x := by
  intro a B σ s H
  let P := SchurFlagFreeRows S q
  let t := schurFlagFramePivotRankSet a
  let p (z : E × P) := schurFlagAnchoredPivot a 1 (B z.2) 0 z.1
  let J (z : E × P) := ENNReal.ofReal (schurFlagLocalJacobianWeight a 1 (B z.2) 0 z.1)
  let c (x : E) := ENNReal.ofReal (‖(Matrix.vandermonde (schurFlagChartEigenvalues x)).det‖ ^ 2)
  let F (x : E) (y : SchurFlagSplitRows S q) :=
    schurFlagComplementDetWeight x (schurFlagSplitRowsMatrix S q y) *
      G (x,schurFlagSplitRowsMatrix S q y)
  have hT (x : E) (b : P) : (x,b) ∈ s ↔ x ∈ t := by
    change (∀ r, (schurFlagRowPivotBlock a ((1 : Matrix R R ℂ) * schurFlagLocalFrame x) r).det ≠ 0) ↔
      ∀ r, (schurFlagRowPivotBlock a (schurFlagLocalFrame x) r).det ≠ 0
    simp only [Matrix.one_mul]
  have hF (x : E) : Measurable (F x) :=
    ((measurable_schurFlagComplementDetWeight x).comp (measurable_schurFlagSplitRowsMatrix S q)).mul
      (hG.comp (measurable_const.prodMk (measurable_schurFlagSplitRowsMatrix S q)))
  by_cases hx : x ∈ t
  · let V := schurFlagLocalFrame x
    let A := schurFlagUpperDirection k m x
    let D := ∏ r : R, ‖(schurFlagRowPivotBlock a V r).det‖ ^ 2
    let J₀ (b : P) := (ENNReal.ofReal D)⁻¹ * schurFlagSplitDensity S q W (p (x,b),b) *
      F x (schurFlagGaussianGraphRows S q V A b)
    have hV : ∀ r, (schurFlagRowPivotBlock a V r).det ≠ 0 := hx
    have hD : 0 < D := Finset.prod_pos (fun r _ ↦ sq_pos_of_pos (norm_pos_iff.mpr (hV r)))
    let K (b : P) := schurFlagComplementDetWeight x (schurFlagPivotCompletedMatrix a 1 (B b) 0 x)
    have hJ (b : P) : J (x,b) = c x * K b * (ENNReal.ofReal D)⁻¹ := by
      unfold J K schurFlagLocalJacobianWeight schurFlagComplementDetWeight
      simp only [Matrix.one_mul,zero_add]
      unfold schurFlagMovingAdaptedMatrix
      simp only [Matrix.one_mul]
      rw [ENNReal.ofReal_div_of_pos hD,ENNReal.ofReal_mul (sq_nonneg _),div_eq_mul_inv]
      rfl
    have hGraph : Measurable (fun b : P ↦ schurFlagGaussianGraphRows S q V A b) := by
      apply Measurable.of_eval
      intro r
      rw [show (fun b : P ↦ schurFlagGaussianGraphRows S q V A b r) =
          fun b ↦ constraintKernelGraph ((schurFlagRowPivotBlock a V r)⁻¹ * schurFlagFreeRowAction S q V r) *ᵥ b r +
            gaussianConstraintPivotShift (schurFlagRowPivotBlock a V r) ((V*A) r) from
          funext (fun b ↦ schurFlagGaussianGraphRows_eq S q V A b r)]
      exact ((continuous_const.matrix_mulVec (continuous_apply r)).add continuous_const).measurable
    have hJ₀ : Measurable J₀ :=
      ((measurable_schurFlagSplitDensity S q W).comp
        (((measurable_schurFlagParameterPivot a 1 B 0).comp ((measurable_const (a := x)).prodMk measurable_id)).prodMk measurable_id)).const_mul _
        |>.mul ((hF x).comp hGraph)
    rw [indicator_of_mem hx]
    have he (b : P) : s.indicator H (x,b) = c x * J₀ b := by
      rw [indicator_of_mem ((hT x b).mpr hx)]
      let X := schurFlagPivotCompletedMatrix a 1 (B b) 0 x
      have hGraphWeight : F x (schurFlagGaussianGraphRows S q V A b)=K b*G (x,X) := by
        unfold F
        rw [schurFlagSplitRowsMatrix_graph]
      change J (x,b) * schurFlagSplitDensity S q W (p (x,b),b)*G (x,X)=_
      rw [hJ]
      unfold J₀
      rw [hGraphWeight]
      ac_rfl
    simp_rw [he]
    rw [lintegral_const_mul (c x) hJ₀]
    have hFib := lintegral_schurFlagGaussianFibre S q hW V A hV (hF x)
    have hp (b : P) : p (x,b) = schurFlagPivotCoordinates k m (schurFlagSolvePivots a V A (B b)) := by
      simp only [p,schurFlagAnchoredPivot,Matrix.one_mul,zero_add,V,A]
    change (c x * ∫⁻ b, J₀ b) = _
    simp only [J₀,hp]
    rw [hFib]
    rfl
  · have he (b : P) : s.indicator H (x,b) = 0 :=
      indicator_of_notMem (fun h ↦ hx ((hT x b).mp h)) _
    rw [indicator_of_notMem hx]
    simp_rw [he,lintegral_zero]

set_option maxHeartbeats 2400000 in
theorem schurFlagAffineRegressedWeight_eq_integral (hW : 0 < W) (x : E) :
    let a := schurFlagSupportedPivotEmbedding S q
    let B := schurFlagFreeMatrix S q
    let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
    let s := schurFlagPivotRankSet (P := SchurFlagFreeRows S q) a 1
    let H (z : E × SchurFlagFreeRows S q) :=
      ENNReal.ofReal (schurFlagLocalJacobianWeight a 1 (B z.2) 0 z.1) *
        schurFlagSplitDensity S q W (schurFlagAnchoredPivot a 1 (B z.2) 0 z.1,z.2)
    (∫⁻ b : SchurFlagFreeRows S q, s.indicator H (x,b)) =
      (schurFlagFramePivotRankSet a).indicator (schurFlagAffineRegressedWeight S q σ) x := by
  intro a B σ s H
  have h := schurFlagAffineRegressedMatrixWeight_eq_integral S q hW
    (fun _ ↦ 1) measurable_const x
  simpa only [mul_one,schurFlagAffineRegressedMatrixWeight_one] using h

theorem measurable_schurFlagAffineRegressedMatrixWeight_indicator (hW : 0 < W)
    (G : E × Matrix R R ℂ → ℝ≥0∞) (hG : Measurable G) :
    let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
    Measurable ((schurFlagFramePivotRankSet (schurFlagSupportedPivotEmbedding S q)).indicator
      (schurFlagAffineRegressedMatrixWeight S q σ G)) := by
  intro σ
  let a := schurFlagSupportedPivotEmbedding S q
  let B := schurFlagFreeMatrix S q
  have hm : Measurable (fun z : E × SchurFlagFreeRows S q ↦
        ENNReal.ofReal (schurFlagLocalJacobianWeight a 1 (B z.2) 0 z.1) *
          schurFlagSplitDensity S q W (schurFlagAnchoredPivot a 1 (B z.2) 0 z.1,z.2) *
          G (z.1,schurFlagPivotCompletedMatrix a 1 (B z.2) 0 z.1)) := by
    refine ((ENNReal.measurable_ofReal.comp (measurable_schurFlagLocalJacobianWeight a 1 B 0)).mul
      ((measurable_schurFlagSplitDensity S q W).comp
        ((measurable_schurFlagParameterPivot a 1 B 0).prodMk measurable_snd))).mul ?_
    exact hG.comp (measurable_fst.prodMk ((measurable_schurFlagSplitMatrix S q).comp
      ((measurable_schurFlagParameterPivot a 1 B 0).prodMk measurable_snd)))
  have he := funext (fun x : E ↦ (schurFlagAffineRegressedMatrixWeight_eq_integral S q hW G hG x).symm)
  rw [he]
  exact (hm.indicator (measurableSet_schurFlagPivotRankSet a 1)).lintegral_prod_right'

theorem measurable_schurFlagAffineRegressedWeight_indicator (hW : 0 < W) :
    let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
    Measurable ((schurFlagFramePivotRankSet (schurFlagSupportedPivotEmbedding S q)).indicator
      (schurFlagAffineRegressedWeight S q σ)) := by
  intro σ
  simpa only [schurFlagAffineRegressedMatrixWeight_one] using
    measurable_schurFlagAffineRegressedMatrixWeight_indicator S q hW (fun _ ↦ 1) measurable_const

set_option maxHeartbeats 2400000 in
theorem lintegral_affineSchurRank_eq_matrixRegression
    (h : L*W = n+1) (hkm : k+m = n+1) (hW : 0 < W) (hk : k ≤ W)
    (G : E × Matrix R R ℂ → ℝ≥0∞) (hG : Measurable G) :
    let d := schurFlagRingLayout h hkm
    let S := schurFlagReindexedRingSupport d
    let q := schurFlagRingPivots d hk
    let a := schurFlagSupportedPivotEmbedding S q
    let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
    let B := schurFlagFreeMatrix S q
    (∫⁻ z : E × SchurFlagFreeRows S q in schurFlagPivotRankSet a 1,
        ENNReal.ofReal (schurFlagLocalJacobianWeight a 1 (B z.2) 0 z.1) *
          schurFlagSplitDensity S q W (schurFlagAnchoredPivot a 1 (B z.2) 0 z.1,z.2) * G (z.1,schurFlagPivotCompletedMatrix a 1 (B z.2) 0 z.1)) =
      ∫⁻ x : E in schurFlagFramePivotRankSet a,
        schurFlagAffineRegressedMatrixWeight S q σ G x := by
  intro d S q a σ B
  let P := SchurFlagFreeRows S q
  let s := schurFlagPivotRankSet (P := P) a 1
  let t := schurFlagFramePivotRankSet a
  let H (z : E × P) := ENNReal.ofReal (schurFlagLocalJacobianWeight a 1 (B z.2) 0 z.1) *
    schurFlagSplitDensity S q W (schurFlagAnchoredPivot a 1 (B z.2) 0 z.1,z.2) *
    G (z.1,schurFlagPivotCompletedMatrix a 1 (B z.2) 0 z.1)
  let F := schurFlagAffineRegressedMatrixWeight S q σ G
  have hs : MeasurableSet s := measurableSet_schurFlagPivotRankSet a 1
  have ht : MeasurableSet t := measurableSet_schurFlagFramePivotRankSet a
  have hH : Measurable H := by
    refine ((ENNReal.measurable_ofReal.comp (measurable_schurFlagLocalJacobianWeight a 1 B 0)).mul
      ((measurable_schurFlagSplitDensity S q W).comp
        ((measurable_schurFlagParameterPivot a 1 B 0).prodMk measurable_snd))).mul ?_
    exact hG.comp (measurable_fst.prodMk ((measurable_schurFlagSplitMatrix S q).comp
      ((measurable_schurFlagParameterPivot a 1 B 0).prodMk measurable_snd)))
  change (∫⁻ z in s, H z) = ∫⁻ x in t, F x
  rw [← lintegral_indicator hs,← lintegral_indicator ht]
  change (∫⁻ z, s.indicator H z ∂(volume : Measure E).prod volume) = _
  rw [lintegral_prod _ (hH.indicator hs).aemeasurable]
  exact lintegral_congr (schurFlagAffineRegressedMatrixWeight_eq_integral S q hW G hG)

set_option maxHeartbeats 2400000 in
theorem lintegral_affineSchurRank_eq_regression
    (h : L*W = n+1) (hkm : k+m = n+1) (hW : 0 < W) (hk : k ≤ W)
    (G : E → ℝ≥0∞) (hG : Measurable G) :
    let d := schurFlagRingLayout h hkm
    let S := schurFlagReindexedRingSupport d
    let q := schurFlagRingPivots d hk
    let a := schurFlagSupportedPivotEmbedding S q
    let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
    let B := schurFlagFreeMatrix S q
    (∫⁻ z : E × SchurFlagFreeRows S q in schurFlagPivotRankSet a 1,
        ENNReal.ofReal (schurFlagLocalJacobianWeight a 1 (B z.2) 0 z.1) *
          schurFlagSplitDensity S q W (schurFlagAnchoredPivot a 1 (B z.2) 0 z.1,z.2) * G z.1) =
      ∫⁻ x : E in schurFlagFramePivotRankSet a,
        schurFlagAffineRegressedWeight S q σ x * G x := by
  intro d S q a σ B
  let P := SchurFlagFreeRows S q
  let s := schurFlagPivotRankSet (P := P) a 1
  let t := schurFlagFramePivotRankSet a
  let H (z : E × P) := ENNReal.ofReal (schurFlagLocalJacobianWeight a 1 (B z.2) 0 z.1) *
    schurFlagSplitDensity S q W (schurFlagAnchoredPivot a 1 (B z.2) 0 z.1,z.2)
  let F := schurFlagAffineRegressedWeight S q σ
  have hs : MeasurableSet s := measurableSet_schurFlagPivotRankSet a 1
  have ht : MeasurableSet t := measurableSet_schurFlagFramePivotRankSet a
  have hH : Measurable H :=
    (ENNReal.measurable_ofReal.comp (measurable_schurFlagLocalJacobianWeight a 1 B 0)).mul
      ((measurable_schurFlagSplitDensity S q W).comp
        ((measurable_schurFlagParameterPivot a 1 B 0).prodMk measurable_snd))
  change (∫⁻ z in s, H z * G z.1) = ∫⁻ x in t, F x * G x
  rw [← lintegral_indicator hs,← lintegral_indicator ht]
  change (∫⁻ z, s.indicator (fun z ↦ H z * G z.1) z ∂(volume : Measure E).prod volume) = _
  have hTot : Measurable (s.indicator (fun z : E × P ↦ H z * G z.1)) :=
    (hH.mul (hG.comp measurable_fst)).indicator hs
  rw [lintegral_prod _ hTot.aemeasurable]
  apply lintegral_congr
  intro x
  have hX : (fun b : P ↦ s.indicator (fun z ↦ H z * G z.1) (x,b)) =
      (fun b : P ↦ s.indicator H (x,b) * G x) := by
    funext b
    by_cases hb : (x,b) ∈ s
    · simp only [indicator_of_mem hb]
    · simp only [indicator_of_notMem hb,zero_mul]
  have hZ : Measurable (fun b : P ↦ s.indicator H (x,b)) :=
    (hH.indicator hs).comp ((measurable_const (a := x)).prodMk measurable_id)
  rw [hX,lintegral_mul_const (G x) hZ]
  have he := schurFlagAffineRegressedWeight_eq_integral S q hW x
  change (∫⁻ b : P, s.indicator H (x,b)) = t.indicator F x at he
  rw [he]
  by_cases hx : x ∈ t
  · simp only [indicator_of_mem hx]
  · simp only [indicator_of_notMem hx,zero_mul]

theorem lintegral_bandSpectralFactorialIntensity_eq_affineSchurRegression
    (h : L*W = n+1) (hkm : k+m = n+1) (hW : 0 < W) (hk : k ≤ W)
    (g : (Fin k → ℂ) → ℝ≥0∞) (hg : Measurable g) :
    let d := schurFlagRingLayout h hkm
    let S := schurFlagReindexedRingSupport d
    let q := schurFlagRingPivots d hk
    let a := schurFlagSupportedPivotEmbedding S q
    let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
    (∫⁻ v, g v ∂bandSpectralFactorialIntensity (matrixLaw W L) k 1 0) =
      ∫⁻ x : E in schurFlagFramePivotRankSet a,
        schurFlagAffineRegressedWeight S q σ x * g (schurFlagChartEigenvalues x) :=
  (lintegral_bandSpectralFactorialIntensity_eq_affineSchurRank h hkm hW hk g hg).trans
    (lintegral_affineSchurRank_eq_regression h hkm hW hk _ (hg.comp measurable_schurFlagChartEigenvalues))

end NHBandPoisson
