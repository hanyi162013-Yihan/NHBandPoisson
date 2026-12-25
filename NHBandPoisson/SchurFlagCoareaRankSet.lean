module

public import NHBandPoisson.SchurFlagDensityCoarea

/-! Enlarge the affine chart integral to all full-rank pivots.
A singular completed spectrum contributes zero to the integral whenever
the matrix-entry law has simple spectrum almost surely. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped Matrix.Norms.Elementwise ENNReal BigOperators

namespace NHBandPoisson

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "E" => SchurFlagChartCoordinates k m

variable {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℂ P] [FiniteDimensional ℂ P] [MeasurableSpace P] [BorelSpace P]

theorem measurable_schurFlagLocalJacobianWeight
    (q : R → Fin k ↪ R) (U : Matrix R R ℂ) (X : P →ₗ[ℂ] Matrix R R ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) :
    Measurable (fun z : E × P ↦ schurFlagLocalJacobianWeight q U (X z.2) A z.1) := by
  let U' (z : E × P) := U * schurFlagChangeFrame z.1
  let B (z : E × P) := A + schurFlagUpperDirection k m z.1
  let M (z : E × P) := schurFlagPivotCompletedMatrix q U (X z.2) A z.1
  let V (z : E × P) := U * schurFlagLocalFrame z.1
  have hFrame : Continuous (schurFlagChangeFrame (k := k) (m := m)) := by
    apply continuous_matrix
    intro i j
    cases i <;> cases j
    · exact (continuous_const.add
        (schurFlagLowerDirection k m).toContinuousLinearMap.continuous).matrix_elem _ _
    · exact continuous_const
    · exact (schurFlagComplementDirection k m).toContinuousLinearMap.continuous.matrix_elem _ _
    · exact continuous_const
  have hU' : Measurable U' :=
    (continuous_const.matrix_mul hFrame).measurable.comp measurable_fst
  have hB : Measurable B := (continuous_const.add
    ((schurFlagUpperDirection k m).toContinuousLinearMap.continuous.comp continuous_fst)).measurable
  have hV : Measurable V :=
    (continuous_const.matrix_mul continuous_schurFlagLocalFrame).measurable.comp measurable_fst
  have hMul {F G : E × P → Matrix R R ℂ} (hF : Measurable F) (hG : Measurable G) :
      Measurable (fun z ↦ F z * G z) := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ (fun l _ ↦
      (hF.eval_matrix (i := i) (j := l)).mul (hG.eval_matrix (i := l) (j := j)))
  have hM : Measurable M := measurable_schurFlagPivotCompletedMatrix q U X A
  have hAdapt : Measurable (fun z ↦ (U' z)⁻¹ * M z * U' z) :=
    hMul (hMul (measurable_complexMatrixInverse.comp hU') hM) hU' 
  have hD : Measurable (fun z ↦ ((U' z)⁻¹ * M z * U' z).toBlocks₂₂) :=
    (continuous_id.matrix_submatrix Sum.inr Sum.inr).measurable.comp hAdapt
  have hvand : Continuous (fun v : Fin k → ℂ ↦ Matrix.vandermonde v) := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply i).pow j.val
  have hDiag : Measurable (fun z : E × P ↦ fun j : Fin k ↦ B z j j) :=
    Measurable.of_eval (fun j ↦ hB.eval_matrix (i := j) (j := j))
  have hS (j : Fin k) : Measurable
      (fun z ↦ B z j j • (1 : Matrix (Fin m) (Fin m) ℂ)) :=
    (hB.eval_matrix (i := j) (j := j)).smul measurable_const
  change Measurable (fun z ↦ (‖(Matrix.vandermonde (fun j ↦ B z j j)).det‖ ^ 2 *
    ∏ j : Fin k, ‖(((U' z)⁻¹ * M z * U' z).toBlocks₂₂ -
      B z j j • (1 : Matrix (Fin m) (Fin m) ℂ)).det‖ ^ 2) /
    ∏ r, ‖(schurFlagRowPivotBlock q (V z) r).det‖ ^ 2)
  apply Measurable.div
  · apply Measurable.mul
    · exact ((continuous_id.matrix_det.comp hvand).measurable.comp hDiag).norm.pow_const _
    · apply Finset.measurable_fun_prod
      intro j _
      apply Measurable.pow_const
      apply Measurable.norm
      apply continuous_id.matrix_det.measurable.comp
      apply Measurable.of_eval_matrix
      intro i l
      exact (hD.eval_matrix (i := i) (j := l)).sub ((hS j).eval_matrix (i := i) (j := l))
  · apply Finset.measurable_fun_prod
    intro r _
    apply Measurable.pow_const
    apply Measurable.norm
    apply continuous_id.matrix_det.measurable.comp
    apply Measurable.of_eval_matrix
    intro i j
    exact hV.eval_matrix (i := q r j) (j := i)

variable [NormedSpace ℝ P] [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P]

theorem schurFlagLIntegral_rankSet_eq_regularSet
    (μ : Measure (E × P)) [IsAddHaarMeasure μ]
    (q : R → Fin k ↪ R) (U : Matrix R R ℂ) (X : P →ₗ[ℂ] Matrix R R ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsUpperTriangular) (hU : ‖U.det‖ = 1)
    (d g : E × P → ℝ≥0∞) (hd : Measurable d) (hg : Measurable g)
    (hSimple : ∀ᵐ y ∂μ.withDensity d,
      (X y.2 + schurFlagInsertPivots q ((schurFlagPivotCoordinates k m).symm y.1)).charpoly.Separable) :
    let p (z : E × P) := schurFlagAnchoredPivot q U (X z.2) A z.1
    let f (z : E × P) := ENNReal.ofReal (schurFlagLocalJacobianWeight q U (X z.2) A z.1) *
      d (p z,z.2) * g z
    (∫⁻ z in schurFlagPivotRankSet q U, f z ∂μ) =
      ∫⁻ z in schurFlagRegularParameterSet q U X A, f z ∂μ := by
  intro p f
  let t := schurFlagPivotRankSet (P := P) q U
  let s := schurFlagRegularParameterSet q U X A
  let j (z : E × P) := schurFlagLocalJacobianWeight q U (X z.2) A z.1
  have hs : MeasurableSet s := measurableSet_schurFlagRegularParameterSet q U X A
  have ht : MeasurableSet t := measurableSet_schurFlagPivotRankSet q U
  have hst : s ⊆ t := fun _ hz ↦ hz.1
  let S := t \ s
  let J := {z | j z = 0}
  let H := S \ J
  have hS : MeasurableSet S := ht.diff hs
  have hJ : MeasurableSet J :=
    measurableSet_eq_fun (measurable_schurFlagLocalJacobianWeight q U X A) measurable_const
  have hH : MeasurableSet H := hS.diff hJ
  have hZero : (∫⁻ z in S ∩ J, f z ∂μ) = 0 := by
    apply setLIntegral_eq_zero (hS.inter hJ)
    intro z hz
    have hj : j z = 0 := hz.2
    change ENNReal.ofReal (j z) * d (p z,z.2) * g z = 0
    simp [hj]
  have hNull : (∫⁻ z in H, f z ∂μ) = 0 := by
    rw [← schurFlagWeightedDensityCoarea_on μ q U X A hA hU hH
      (fun _ hz ↦ hz.1.1) (fun _ hz ↦ hz.2) d g hd hg]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hSimple] with y hy
    apply ENNReal.tsum_eq_zero.mpr
    intro x
    exfalso
    have hx : (x.val,y.2) ∈ H := x.property.1
    apply hx.1.2
    refine ⟨hx.1.1,?_⟩
    have hp : p (x.val,y.2) = y.1 := x.property.2
    change (X y.2 + schurFlagInsertPivots q
      ((schurFlagPivotCoordinates k m).symm (p (x.val,y.2)))).charpoly.Separable
    rwa [hp]
  have hSplit : (∫⁻ z in S, f z ∂μ) = 0 := by
    have he : H ∪ S ∩ J = S := by ext z; simp [H]
    have hdisj : Disjoint H (S ∩ J) := by
      exact disjoint_left.mpr (fun _ hx hy ↦ hx.2 hy.2)
    rw [← he,lintegral_union (hS.inter hJ) hdisj,hNull,hZero,add_zero]
  change (∫⁻ z in t, f z ∂μ) = ∫⁻ z in s, f z ∂μ
  rw [← Set.union_sdiff_cancel hst,lintegral_union hS Set.disjoint_sdiff_right,hSplit,add_zero]

end NHBandPoisson
