module

public import NHBandPoisson.JointProjectiveGaussianFibre
public import NHBandPoisson.JointConstraintEntryAction
public import NHBandPoisson.BoxResolventMoments

/-! The determinant moment on the Gaussian fibre of two projective lines. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix ComplexConjugate ENNReal

namespace NHBandPoisson

variable {n : ℕ}

private theorem measurable_matrix_product {I J K Ω : Type*} [Fintype J] [MeasurableSpace Ω]
    {f : Ω → Matrix I J ℂ} {g : Ω → Matrix J K ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ f x*g x) := by
  apply Measurable.of_eval_matrix
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ (fun k _ ↦ hf.eval_matrix.mul hg.eval_matrix)

private theorem measurable_matrix_star {I J Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → Matrix I J ℂ} (hf : Measurable f) :
    Measurable (fun x ↦ (f x)ᴴ) := by
  apply Measurable.of_eval_matrix
  intro i j
  simp only [Matrix.conjTranspose_apply,Complex.star_def]
  exact Complex.continuous_conj.measurable.comp hf.eval_matrix

private theorem measurable_matrix_mulVec {I J Ω : Type*} [Fintype J] [MeasurableSpace Ω]
    {f : Ω → Matrix I J ℂ} {g : Ω → J → ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ f x*ᵥg x) := by
  apply measurable_pi_iff.mpr
  intro i
  simp only [Matrix.mulVec_apply,dotProduct,Matrix.row]
  exact Finset.measurable_sum _ (fun k _ ↦ hf.eval_matrix.mul ((measurable_pi_apply k).comp hg))

abbrev JointLinePair (n : ℕ) := (Fin (n+1) → ℂ) × (Fin (n+1) → ℂ)

theorem continuous_jointFullConstraintMatrix (S : Fin (n+1) → Fin (n+1) → Prop) :
    Continuous (fun p : JointLinePair n ↦ jointFullConstraintMatrix S p.1 p.2) := by
  apply continuous_matrix
  intro i q
  unfold jointFullConstraintMatrix
  rcases i with i | i
  · by_cases h : q.val.1=i
    · simp only [Matrix.of_apply,Sum.elim_inl,ite_eq_left h]
      change Continuous ((fun v : Fin (n+1) → ℂ ↦ v q.val.2) ∘ Prod.snd)
      exact (continuous_apply q.val.2).comp continuous_snd
    · simp only [Matrix.of_apply,Sum.elim_inl,ite_eq_right h]
      exact continuous_const
  · by_cases h : q.val.2=i
    · simp only [Matrix.of_apply,Sum.elim_inr,ite_eq_left h]
      change Continuous ((fun v : Fin (n+1) → ℂ ↦ v q.val.1) ∘ Prod.fst)
      exact (continuous_apply q.val.1).comp continuous_fst
    · simp only [Matrix.of_apply,Sum.elim_inr,ite_eq_right h]
      exact continuous_const

theorem continuous_jointTrimmedConstraintMatrix (S : Fin (n+1) → Fin (n+1) → Prop) :
    Continuous (fun p : JointLinePair n ↦ jointTrimmedConstraintMatrix S p.1 p.2) :=
  (continuous_jointFullConstraintMatrix S).matrix_submatrix (jointTrimmedConstraintIndex n) id

theorem measurable_jointConstraintGraphMatrix (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j) :
    Measurable (fun p : JointLinePair n ↦ jointConstraintGraphMatrix S hS p.1 p.2) := by
  let P (p : JointLinePair n) := jointTrimmedPivotMatrix S hS p.1 p.2
  let Q (p : JointLinePair n) := jointTrimmedFreeMatrix S hS p.1 p.2
  have hP : Continuous P := (continuous_jointTrimmedConstraintMatrix S).matrix_submatrix id _
  have hQ : Continuous Q := (continuous_jointTrimmedConstraintMatrix S).matrix_submatrix id _
  have hC := measurable_matrix_product (measurable_complexMatrixInverse.comp hP.measurable) hQ.measurable
  apply Measurable.of_eval_matrix
  intro i j
  let e := jointSplitIndexEquiv S hS
  change Measurable (fun p : JointLinePair n ↦
    (e.symm i).elim (fun k ↦ -(((P p)⁻¹*(Q p)) k j)) (fun k ↦ (1:Matrix _ _ ℂ) k j))
  generalize e.symm i=x
  rcases x with k | k
  · exact (hC.eval_matrix (i:=k) (j:=j)).neg
  · exact measurable_const

theorem measurable_jointConstraintProjection (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j) :
    Measurable (fun p : JointLinePair n ↦ kernelCoordinateProjection (jointConstraintGraphMatrix S hS p.1 p.2)) := by
  let B (p : JointLinePair n) := jointConstraintGraphMatrix S hS p.1 p.2
  have hB : Measurable B := measurable_jointConstraintGraphMatrix S hS
  have hStar := measurable_matrix_star hB
  have hInv := measurable_complexMatrixInverse.comp (measurable_matrix_product hStar hB)
  exact measurable_matrix_product (measurable_matrix_product hB hInv) hStar

theorem continuous_jointNormalizedConstraintVolume (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S] :
    Continuous (fun p : JointLinePair n ↦ jointNormalizedConstraintVolume S p.1 p.2) := by
  unfold jointNormalizedConstraintVolume jointFullConstraintGram
  let C (p : JointLinePair n) := jointFullConstraintMatrix S p.1 p.2
  have hC : Continuous C := continuous_jointFullConstraintMatrix S
  have hG := (hC.matrix_mul hC.matrix_conjTranspose).matrix_adjugate
  have hA : Continuous (fun p : JointLinePair n ↦ (C p*(C p)ᴴ).adjugate.trace) := by
    unfold Matrix.trace Matrix.diag
    exact continuous_finsetSum _ (fun i _ ↦ hG.matrix_elem i i)
  exact (Complex.continuous_re.comp hA).div_const _

theorem measurable_jointAugmentedDetWeight :
    Measurable (fun p : Matrix (Fin (n+1)) (Fin (n+1)) ℂ × JointLinePair n ↦
      jointAugmentedDetWeight p.1 p.2.1 p.2.2) := by
  let X := Matrix (Fin (n+1)) (Fin (n+1)) ℂ × JointLinePair n
  let Y (p : X) := p.1+Matrix.vecMulVec (fun i ↦ conj (p.2.1 i)) (fun i ↦ conj (p.2.2 i))
  have hY : Measurable Y := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [Y,Matrix.add_apply,Matrix.vecMulVec_apply]
    have h₁ := Complex.continuous_conj.measurable.comp ((measurable_pi_apply i).comp
      (measurable_snd.fst : Measurable (fun p : X ↦ p.2.1)))
    have h₂ := Complex.continuous_conj.measurable.comp ((measurable_pi_apply j).comp
      (measurable_snd.snd : Measurable (fun p : X ↦ p.2.2)))
    exact measurable_fst.eval_matrix.add (h₁.mul h₂)
  exact (continuous_id.matrix_det.norm.pow 4).measurable.comp hY

noncomputable def jointProjectedDetFibre (W : ℕ) (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j,JointScalarPivot i j → S i j) (z : ℂ) (l r : Fin (n+1) → ℂ) : ℝ≥0∞ :=
  let P := kernelCoordinateProjection (jointConstraintGraphMatrix S hS l r)
  let s := jointSpectralDiagonalEntries S z
  ENNReal.ofReal (Real.exp (-(3*(W:ℝ))*directionLengthSq (s-P*ᵥs)))*∫⁻ x,
    ENNReal.ofReal (jointAugmentedDetWeight (jointMatrixOfEntries S (P*ᵥ(x-s))) l r)
      ∂Measure.pi (fun _ : JointSupportedEntry S ↦ entryLaw W)

set_option maxHeartbeats 2000000 in
theorem measurable_jointProjectedDetFibre (W : ℕ) (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j,JointScalarPivot i j → S i j) :
    Measurable (fun p : ℂ × JointLinePair n ↦ jointProjectedDetFibre W S hS p.1 p.2.1 p.2.2) := by
  let I := JointSupportedEntry S
  let X := ℂ × JointLinePair n
  let T (p : X) := kernelCoordinateProjection (jointConstraintGraphMatrix S hS p.2.1 p.2.2)
  let d (p : X) := jointSpectralDiagonalEntries S p.1
  have hT : Measurable T := (measurable_jointConstraintProjection S hS).comp measurable_snd
  have hd : Measurable d := measurable_pi_iff.mpr (fun i ↦ by
    by_cases h : i.val.1=i.val.2
    · simpa only [d,jointSpectralDiagonalEntries,ite_eq_left h] using (measurable_fst : Measurable (fun p : X ↦ p.1))
    · simpa only [d,jointSpectralDiagonalEntries,ite_eq_right h] using (measurable_const (a:=(0:ℂ))))
  have hE : Measurable (fun p : X ↦ ENNReal.ofReal (Real.exp (-(3*(W:ℝ))*directionLengthSq (d p-T p*ᵥd p)))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((continuous_directionLengthSq.measurable.comp (hd.sub (measurable_matrix_mulVec hT hd))).const_mul _))
  let e (q : X × (I → ℂ)) := q.2-d q.1
  have he : Measurable e := measurable_snd.sub (hd.comp measurable_fst)
  let Y (q : X × (I → ℂ)) := jointMatrixOfEntries S (T q.1*ᵥe q)
  have hY : Measurable Y :=
    (continuous_jointMatrixOfEntries S).measurable.comp (measurable_matrix_mulVec (hT.comp measurable_fst) he)
  let F (q : X × (I → ℂ)) := ENNReal.ofReal (jointAugmentedDetWeight (Y q) q.1.2.1 q.1.2.2)
  have hF : Measurable F := by
    let g (q : X × (I → ℂ)) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ × JointLinePair n := (Y q,q.1.2)
    have hg : Measurable g := hY.prodMk measurable_fst.snd
    change Measurable (ENNReal.ofReal ∘ ((fun p : Matrix (Fin (n+1)) (Fin (n+1)) ℂ × JointLinePair n ↦
      jointAugmentedDetWeight p.1 p.2.1 p.2.2) ∘ g))
    exact ENNReal.measurable_ofReal.comp (measurable_jointAugmentedDetWeight.comp hg)
  have hFI : Measurable (fun p : X ↦ ∫⁻ x : I → ℂ, F (p,x) ∂Measure.pi (fun _ : I ↦ entryLaw W)) :=
    hF.lintegral_prod_right'
  change Measurable (fun p : X ↦ ENNReal.ofReal (Real.exp (-(3*(W:ℝ))*directionLengthSq (d p-T p*ᵥd p)))*
    ∫⁻ x : I → ℂ, F (p,x) ∂Measure.pi (fun _ : I ↦ entryLaw W))
  exact hE.mul hFI

end NHBandPoisson
