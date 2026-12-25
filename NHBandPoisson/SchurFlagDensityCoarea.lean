module

public import NHBandPoisson.SchurFlagParameterizedCoarea
public import NHBandPoisson.BoxResolventMoments

/-! The weighted Schur chart identity for a matrix-entry density. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped Matrix.Norms.Elementwise ENNReal

namespace NHBandPoisson

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "E" => SchurFlagChartCoordinates k m

theorem measurable_schurFlagParameterPivot {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    [MeasurableSpace P] [BorelSpace P]
    (q : R → Fin k ↪ R) (U : Matrix R R ℂ) (X : P →ₗ[ℂ] Matrix R R ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) :
    Measurable (fun w : E × P ↦ schurFlagAnchoredPivot q U (X w.2) A w.1) := by
  let V (z : E × P) := U * schurFlagLocalFrame z.1
  let T (z : E × P) := A + schurFlagUpperDirection k m z.1
  let B (z : E × P) := X z.2
  have hV : Continuous V := continuous_const.matrix_mul (continuous_schurFlagLocalFrame.comp continuous_fst)
  have hT : Continuous T :=
    continuous_const.add ((schurFlagUpperDirection k m).toContinuousLinearMap.continuous.comp continuous_fst)
  have hB : Continuous B := X.toContinuousLinearMap.continuous.comp continuous_snd
  have hR : Continuous (fun z : E × P ↦ V z * T z - B z * V z) :=
    (hV.matrix_mul hT).sub (hB.matrix_mul hV)
  have hm (r : R) : Measurable (fun z : E × P ↦
      schurFlagRowPivotBlock q (V z) r) := by
    apply (continuous_matrix ?_).measurable
    intro i j
    exact hV.matrix_elem (q r j) i
  have hp : Measurable (fun (z : E × P) ↦ schurFlagSolvePivots q (V z) (T z) (B z)) := by
    refine Measurable.of_eval (fun r ↦ ?_)
    change Measurable (fun z : E × P ↦
      (schurFlagRowPivotBlock q (V z) r)⁻¹ *ᵥ (V z * T z - B z * V z) r)
    have hc : Continuous (fun p : Matrix (Fin k) (Fin k) ℂ × (Fin k → ℂ) ↦ p.1 *ᵥ p.2) :=
      continuous_fst.matrix_mulVec continuous_snd
    exact (hc.measurable.comp
      ((measurable_complexMatrixInverse.comp (hm r)).prodMk
        ((continuous_apply r).comp hR).measurable))
  exact (schurFlagPivotCoordinates k m).toLinearMap.toContinuousLinearMap.continuous.measurable.comp hp

def schurFlagRegularParameterSet {P : Type*} (q : R → Fin k ↪ R)
    (U : Matrix R R ℂ) (X : P → Matrix R R ℂ) (A : Matrix (Fin k) (Fin k) ℂ) : Set (E × P) :=
  {z | (∀ r, (schurFlagRowPivotBlock q (U * schurFlagLocalFrame z.1) r).det ≠ 0) ∧
    (schurFlagPivotCompletedMatrix q U (X z.2) A z.1).charpoly.Separable}

theorem measurable_schurFlagPivotCompletedMatrix {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    [MeasurableSpace P] [BorelSpace P]
    (q : R → Fin k ↪ R) (U : Matrix R R ℂ) (X : P →ₗ[ℂ] Matrix R R ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) :
    Measurable (fun z : E × P ↦ schurFlagPivotCompletedMatrix q U (X z.2) A z.1) := by
  let p (z : E × P) := schurFlagAnchoredPivot q U (X z.2) A z.1
  let J := (schurFlagPivotCoordinates k m).symm.toLinearMap.toContinuousLinearMap
  have hp : Measurable p := measurable_schurFlagParameterPivot q U X A
  have hX : Measurable (fun z : E × P ↦ X z.2) :=
    X.toContinuousLinearMap.continuous.measurable.comp measurable_snd
  have hEntry : Measurable (fun z : E × P ↦ schurFlagInsertPivots q (J (p z))) := by
    apply Measurable.of_eval_matrix
    intro r j
    by_cases h : j ∈ range (q r)
    · obtain ⟨a,rfl⟩ := h
      simp only [schurFlagInsertPivots_apply_pivot]
      exact (measurable_pi_apply a).comp ((measurable_pi_apply r).comp
        (J.continuous.measurable.comp hp))
    · simp only [schurFlagInsertPivots_apply_free _ _ _ _ h]
      exact measurable_const
  apply Measurable.of_eval_matrix
  intro i j
  exact (hX.eval_matrix (i := i) (j := j)).add (hEntry.eval_matrix (i := i) (j := j))

def schurFlagPivotRankSet {P : Type*} (q : R → Fin k ↪ R)
    (U : Matrix R R ℂ) : Set (E × P) :=
  {z | ∀ r, (schurFlagRowPivotBlock q (U * schurFlagLocalFrame z.1) r).det ≠ 0}

theorem measurableSet_schurFlagPivotRankSet {P : Type*} [MeasurableSpace P]
    (q : R → Fin k ↪ R) (U : Matrix R R ℂ) :
    MeasurableSet (schurFlagPivotRankSet (P := P) q U) := by
  have hV : Measurable (fun z : E × P ↦ U * schurFlagLocalFrame z.1) :=
    (continuous_const.matrix_mul continuous_schurFlagLocalFrame).measurable.comp measurable_fst
  have hDet (r : R) : Measurable (fun z : E × P ↦
      (schurFlagRowPivotBlock q (U * schurFlagLocalFrame z.1) r).det) := by
    apply continuous_id.matrix_det.measurable.comp
    apply Measurable.of_eval_matrix
    intro i j
    exact hV.eval_matrix (i := q r j) (j := i)
  rw [show schurFlagPivotRankSet (P := P) q U =
      ⋂ r : R, {z | (schurFlagRowPivotBlock q (U * schurFlagLocalFrame z.1) r).det ≠ 0}
      by ext z; simp [schurFlagPivotRankSet]]
  exact MeasurableSet.iInter (fun r ↦ (measurableSet_eq_fun (hDet r) measurable_const).compl)

theorem measurableSet_schurFlagRegularParameterSet {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    [MeasurableSpace P] [BorelSpace P]
    (q : R → Fin k ↪ R) (U : Matrix R R ℂ) (X : P →ₗ[ℂ] Matrix R R ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) :
    MeasurableSet (schurFlagRegularParameterSet q U X A) :=
  (measurableSet_schurFlagPivotRankSet q U).inter
    (measurableSet_charpoly_separable.preimage (measurable_schurFlagPivotCompletedMatrix q U X A))

/-- The matrix density is evaluated at the completed matrix coordinates
inside the Schur chart integral. -/
theorem schurFlagWeightedDensityCoarea_on {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    [NormedSpace ℝ P] [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P]
    (μ : Measure (E × P)) [IsAddHaarMeasure μ]
    (q : R → Fin k ↪ R) (U : Matrix R R ℂ) (X : P →ₗ[ℂ] Matrix R R ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsUpperTriangular) (hU : ‖U.det‖ = 1)
    {s : Set (E × P)} (hs : MeasurableSet s)
    (hM : s ⊆ schurFlagPivotRankSet q U)
    (hJ : ∀ z ∈ s, schurFlagLocalJacobianWeight q U (X z.2) A z.1 ≠ 0)
    (d g : E × P → ℝ≥0∞) (hd : Measurable d) (hg : Measurable g) :
    let p (w : E × P) := schurFlagAnchoredPivot q U (X w.2) A w.1
    (∫⁻ w : E × P, (∑' x : {x : E | (x,w.2) ∈ s ∧ p (x,w.2) = w.1}, g (x,w.2)) ∂μ.withDensity d) =
      ∫⁻ z in s, ENNReal.ofReal (schurFlagLocalJacobianWeight q U (X z.2) A z.1) *
        d (p z,z.2) * g z ∂μ := by
  intro p
  have hp : Measurable p := measurable_schurFlagParameterPivot q U X A
  let t (w : E × P) := ∑' x : {x : E | (x,w.2) ∈ s ∧ p (x,w.2) = w.1}, g (x,w.2)
  let G (z : E × P) := d (p z,z.2) * g z
  have hG : Measurable G := (hd.comp (hp.prodMk measurable_snd)).mul hg
  have ht : Measurable t :=
    (schurFlagWeightedParameterizedCoarea_of_ne_zero μ q U X A hA hU hs (fun _ hz ↦ hM hz) hJ g hg).1
  have hT (w : E × P) :
      (∑' x : {x : E | (x,w.2) ∈ s ∧ p (x,w.2) = w.1}, G (x,w.2)) = d w * t w := by
    rw [show t w = (∑' x : {x : E | (x,w.2) ∈ s ∧ p (x,w.2) = w.1}, g (x,w.2)) from rfl,
      ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro x
    change d (p (x,w.2),w.2) * g (x,w.2) = d w * g (x,w.2)
    rw [x.property.2]
  have hArea := (schurFlagWeightedParameterizedCoarea_of_ne_zero μ q U X A hA hU hs (fun _ hz ↦ hM hz) hJ G hG).2
  change (∫⁻ w, t w ∂μ.withDensity d) = _
  rw [lintegral_withDensity_eq_lintegral_mul μ hd ht]
  change (∫⁻ w, d w * t w ∂μ) = _
  simp_rw [← hT]
  refine hArea.trans ?_
  apply setLIntegral_congr_fun hs
  intro z _
  exact (mul_assoc _ _ _).symm

/-- The matrix density is evaluated at the completed matrix coordinates
inside the Schur chart integral. -/
theorem schurFlagWeightedDensityCoarea {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    [NormedSpace ℝ P] [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P]
    (μ : Measure (E × P)) [IsAddHaarMeasure μ]
    (q : R → Fin k ↪ R) (U : Matrix R R ℂ) (X : P →ₗ[ℂ] Matrix R R ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsUpperTriangular) (hU : ‖U.det‖ = 1)
    (d g : E × P → ℝ≥0∞) (hd : Measurable d) (hg : Measurable g) :
    let s := schurFlagRegularParameterSet q U X A
    let p (w : E × P) := schurFlagAnchoredPivot q U (X w.2) A w.1
    (∫⁻ w : E × P, (∑' x : {x : E | (x,w.2) ∈ s ∧ p (x,w.2) = w.1}, g (x,w.2)) ∂μ.withDensity d) =
      ∫⁻ z in s, ENNReal.ofReal (schurFlagLocalJacobianWeight q U (X z.2) A z.1) *
        d (p z,z.2) * g z ∂μ :=
  schurFlagWeightedDensityCoarea_on μ q U X A hA hU
    (measurableSet_schurFlagRegularParameterSet q U X A) (fun _ hz ↦ hz.1)
    (fun z hz ↦ schurFlagLocalJacobianWeight_ne_zero q U (X z.2) A hA z.1 hU hz.1 hz.2)
    d g hd hg

end NHBandPoisson
