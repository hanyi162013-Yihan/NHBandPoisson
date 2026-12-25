module

public import NHBandPoisson.CrossoverArcSchurOrdinaryWitness
public import NHBandPoisson.PolynomialNull

/-! The ordinary complementary characteristic coefficient is nonzero
almost surely under the spatially pinned Gaussian regression. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped NNReal ComplexConjugate

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R
variable (d : (Fin 1 ⊕ Fin m) ≃ Site (1+k) (l+1))
variable (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
local notation "S" => schurFlagReindexedRingSupport d
local notation "Y" => SchurFlagSplitRows S q
local notation "I[" i "]" => Fin 1 ⊕ SchurFlagFreeLabel S q i

theorem exists_crossoverArcSpatialRegressedMatrix_coeff_one_ne_zero (a : R→ℂ) (u : U)
    (hu : ∀ i,u.val i (Sum.inl 0)≠0) :
    ∃ x : Y,(crossoverRankOneSpatialRegressedMatrix d q a u x-Matrix.diagonal a).charpoly.coeff 1≠0 := by
  let v (i : Site (1+k) (l+1)) := u.val (d.symm i) (Sum.inl 0)
  obtain ⟨B,hB,hPin,hCoeff⟩ := exists_crossoverArcSupportedOrdinaryWitness
    (by omega : 0<1+k) (Nat.succ_pos l) v (fun i ↦ hu (d.symm i))
  let M := B.submatrix d d
  let Q := schurFlagUnitaryColumns u
  have hMQ : M*Q=0 := by
    ext i j
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    simp only [Matrix.mul_apply,Matrix.zero_apply]
    rw [← d.symm.sum_comp]
    simpa [M,Q,schurFlagUnitaryColumns,v,Matrix.mulVec,dotProduct] using congrFun hPin (d i)
  let A := M+Matrix.diagonal a
  let x := schurFlagSplitAmbientNoise S q A
  have hA : ∀ i j,¬S i j → A i j=0 := by
    intro i j hij
    have hn : i≠j := fun he ↦ hij (by subst j; exact Or.inl rfl)
    simp only [A,Matrix.add_apply,Matrix.diagonal_apply_ne _ hn,add_zero,M,Matrix.submatrix_apply]
    exact hB _ _ hij
  have hx : schurFlagSplitRowsMatrix S q x=A := schurFlagSplitRowsMatrix_ambientNoise S q A hA
  have hX (i : R) : schurFlagSplitConstraint S q Q i *ᵥ x i = a i • Q i := by
    rw [← schurFlagSplitRowsMatrix_mul S q Q x i,hx]
    funext j
    simp [A,Matrix.add_mul,hMQ,Matrix.diagonal_mul,Pi.smul_apply,smul_eq_mul]
  have hReg : crossoverRankOneSpatialRegressedMatrix d q a u x=A := by
    rw [← hx]
    unfold crossoverRankOneSpatialRegressedMatrix
    congr 1
    funext i
    change x i-gaussianConstraintLift (schurFlagSplitConstraint S q Q i)
      (schurFlagSplitConstraint S q Q i *ᵥ x i)+
      gaussianConstraintLift (schurFlagSplitConstraint S q Q i) (a i • Q i)=x i
    rw [hX i,sub_add_cancel]
  refine ⟨x,?_⟩
  rw [hReg,show A-Matrix.diagonal a=M by simp [A]]
  simpa only [M,show (B.submatrix d d).charpoly=B.charpoly from Matrix.charpoly_reindex d.symm B] using hCoeff

private def crossoverArcSpatialRegressionResidual (u : U) (i : R) : Matrix R I[i] ℂ :=
  let E := schurFlagRowInsertion S q i
  let C := schurFlagSplitConstraint S q (schurFlagUnitaryColumns u) i
  E-E*(Cᴴ*(C*Cᴴ)⁻¹)*C

private def crossoverArcSpatialRegressionMean (a : R→ℂ) (u : U) (i : R) : R→ℂ :=
  schurFlagRowInsertion S q i *ᵥ gaussianConstraintLift
    (schurFlagSplitConstraint S q (schurFlagUnitaryColumns u) i) (a i • schurFlagUnitaryColumns u i)

private theorem crossoverArcSpatialRegressedMatrix_row (a : R→ℂ) (u : U) (x : Y) (i : R) :
    crossoverRankOneSpatialRegressedMatrix d q a u x i =
      crossoverArcSpatialRegressionResidual d q u i *ᵥ x i + crossoverArcSpatialRegressionMean d q a u i := by
  unfold crossoverRankOneSpatialRegressedMatrix
  rw [schurFlagSplitRowsMatrix_eq_rowInsertion]
  simp only [crossoverRankOneSpatialRows,crossoverArcSpatialRegressionMean,
    crossoverArcSpatialRegressionResidual,gaussianConstraintLift,Matrix.mulVec_add,
    Matrix.mulVec_sub,Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.mul_assoc]

set_option maxHeartbeats 1700000 in
theorem ae_crossoverArcSpatialRegressedMatrix_coeff_one_ne_zero {σ : ℝ≥0} (hσ : 0<σ)
    (a : R→ℂ) (u : U) (hu : ∀ i,u.val i (Sum.inl 0)≠0) :
    ∀ᵐ x ∂schurFlagRegressionSampleLaw S q σ,
      (crossoverRankOneSpatialRegressedMatrix d q a u x-Matrix.diagonal a).charpoly.coeff 1≠0 := by
  classical
  let J := Σ i : R,I[i]
  let C : ℂ →+* MvPolynomial J ℂ := MvPolynomial.C
  let T : Matrix R R (MvPolynomial J ℂ) := fun i j ↦
    (∑ t : I[i],C (crossoverArcSpatialRegressionResidual d q u i j t)*MvPolynomial.X ⟨i,t⟩) +
      C (crossoverArcSpatialRegressionMean d q a u i j-Matrix.diagonal a i j)
  let P := T.charpoly.coeff 1
  let e := MeasurableEquiv.piCurry (fun (i : R) (_ : I[i]) ↦ ℂ)
  have he (x : J→ℂ) :
      MvPolynomial.eval x P=
        (crossoverRankOneSpatialRegressedMatrix d q a u (e x)-Matrix.diagonal a).charpoly.coeff 1 := by
    have hT : T.map (MvPolynomial.eval x)=crossoverRankOneSpatialRegressedMatrix d q a u (e x)-
        Matrix.diagonal a := by
      ext i j
      change (MvPolynomial.eval x) (T i j)=
        (crossoverRankOneSpatialRegressedMatrix d q a u (e x)-Matrix.diagonal a) i j
      simp only [T,C,map_add,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,
        Matrix.sub_apply,crossoverArcSpatialRegressedMatrix_row,Pi.add_apply,Matrix.mulVec,dotProduct,
        e,MeasurableEquiv.piCurry_apply,Sigma.curry]
      abel
    rw [← Polynomial.coeff_map,← Matrix.charpoly_map,hT]
  have hP : P≠0 := by
    obtain ⟨x,hx⟩ := exists_crossoverArcSpatialRegressedMatrix_coeff_one_ne_zero d q a u hu
    intro h
    apply hx
    rw [← e.apply_symm_apply x,← he,h,map_zero]
  let μ := Measure.pi (fun _ : J ↦ circularGaussian σ)
  have hμ : MeasurePreserving e μ (schurFlagRegressionSampleLaw S q σ) :=
    measurePreserving_piCurry (fun (i : R) (_ : I[i]) ↦ circularGaussian σ)
  let : NullSingletonClass (circularGaussian σ) := nullSingletonClass_circularGaussian hσ.ne'
  have hp := ae_eval_ne_zero_pi (circularGaussian σ) P hP
  rw [← hμ.map_eq]
  apply e.measurableEmbedding.ae_map_iff.mpr
  filter_upwards [hp] with x hx
  rwa [← he]

end NHBandPoisson
