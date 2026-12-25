module

public import NHBandPoisson.JointPhaseAmplitudeFrame
public import NHBandPoisson.JointPhaseRowFactoring

/-! The augmented amplitude block is exactly diagonal in the dual
left and right bond bases. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {n : ℕ}

noncomputable def pathPhaseEdgeScale (u t : Fin (n+1) → ℝ) (e : Fin n) : ℂ :=
  (Real.sqrt (pathAmplitudeEdgeNormSq u t e):ℂ)⁻¹

theorem pathPhaseEdgeScale_ne_zero (u t : Fin (n+1) → ℝ) (hu : ∀ i, 0<u i) (ht : ∀ i, 0<t i) (e : Fin n) :
    pathPhaseEdgeScale u t e≠0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (pathAmplitudeEdgeNormSq_pos hu ht e)).ne')

noncomputable def pathPhaseAlignedAmplitude (u : Fin (n+1) → ℝ) : Fin (n+1) → ℂ :=
  fun i ↦ (Real.sqrt (u i):ℂ)

noncomputable def pathPhaseAugmentedAmplitude (u t : Fin (n+1) → ℝ) (y : Fin n → ℂ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  pathAmplitudeExpansion u t y+Matrix.vecMulVec (pathPhaseAlignedAmplitude u) (pathPhaseAlignedAmplitude t)

theorem pathPhaseAmplitudeAnalysis_mulVec_edge (u : Fin (n+1) → ℝ) (c : Fin n → ℂ)
    (hu : ∀ i, 0<u i) (hc : ∀ e, c e≠0) (e : Fin n) :
    pathPhaseAmplitudeAnalysis u c *ᵥ (fun i ↦ c e*pathPhaseLeftEdgeVector u e i)=
      Pi.single e.castSucc 1 := by
  funext i
  have h := congrArg (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ ↦ A i e.castSucc)
    (pathPhaseAmplitudeAnalysis_mul_frame u c hu hc)
  simpa only [Matrix.mul_apply,pathPhaseAmplitudeFrame,Matrix.of_apply,Fin.lastCases_castSucc,
    Matrix.one_apply,Pi.single_apply,Matrix.mulVec,dotProduct] using h

theorem pathPhaseAmplitudeAnalysis_mulVec_line (u : Fin (n+1) → ℝ) (c : Fin n → ℂ)
    (hu : ∀ i, 0<u i) (hc : ∀ e, c e≠0) :
    pathPhaseAmplitudeAnalysis u c *ᵥ pathPhaseAlignedAmplitude u=Pi.single (Fin.last n) 1 := by
  funext i
  have h := congrArg (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ ↦ A i (Fin.last n))
    (pathPhaseAmplitudeAnalysis_mul_frame u c hu hc)
  simpa only [Matrix.mul_apply,pathPhaseAmplitudeFrame,Matrix.of_apply,Fin.lastCases_last,
    Matrix.one_apply,Pi.single_apply,Matrix.mulVec,dotProduct,pathPhaseAlignedAmplitude] using h

theorem pathPhaseAmplitudeAnalysis_augmentedAmplitude (u t : Fin (n+1) → ℝ)
    (hu : ∀ i, 0<u i) (ht : ∀ i, 0<t i) (y : Fin n → ℂ) :
    pathPhaseAmplitudeAnalysis u (pathPhaseEdgeScale u t)*pathPhaseAugmentedAmplitude u t y*
      (pathPhaseAmplitudeAnalysis t (fun _ ↦ 1))ᵀ=pathPhaseEdgeDiagonal y 1 := by
  let L := pathPhaseAmplitudeAnalysis u (pathPhaseEdgeScale u t)
  let R := pathPhaseAmplitudeAnalysis t (fun _ ↦ 1)
  have hLE (e : Fin n) : L*ᵥ (fun i ↦ pathPhaseLeftEdgeVector u e i/
      (Real.sqrt (pathAmplitudeEdgeNormSq u t e):ℂ))=Pi.single e.castSucc 1 := by
    simpa only [L,pathPhaseEdgeScale,div_eq_mul_inv,mul_comm] using
      pathPhaseAmplitudeAnalysis_mulVec_edge u (pathPhaseEdgeScale u t) hu
        (pathPhaseEdgeScale_ne_zero u t hu ht) e
  have hRE (e : Fin n) : pathPhaseLeftEdgeVector t e ᵥ* Rᵀ=Pi.single e.castSucc 1 := by
    rw [Matrix.vecMul_transpose]
    simpa only [R,one_mul] using pathPhaseAmplitudeAnalysis_mulVec_edge t (fun _ ↦ 1) ht
      (fun _ ↦ one_ne_zero) e
  have hL : L*ᵥ pathPhaseAlignedAmplitude u=Pi.single (Fin.last n) 1 :=
    pathPhaseAmplitudeAnalysis_mulVec_line u (pathPhaseEdgeScale u t) hu
      (pathPhaseEdgeScale_ne_zero u t hu ht)
  have hR : pathPhaseAlignedAmplitude t ᵥ* Rᵀ=Pi.single (Fin.last n) 1 := by
    rw [Matrix.vecMul_transpose]
    exact pathPhaseAmplitudeAnalysis_mulVec_line t (fun _ ↦ 1) ht (fun _ ↦ one_ne_zero)
  change L*pathPhaseAugmentedAmplitude u t y*Rᵀ=_
  simp only [pathPhaseAugmentedAmplitude,pathAmplitudeExpansion,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,pathNormalizedAmplitudeEdge_eq_vecMulVec,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,hLE,hRE,hL,hR]
  ext i j
  by_cases hij : i=j
  · subst j
    refine Fin.lastCases ?_ (fun e ↦ ?_) i
    · simp [pathPhaseEdgeDiagonal,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,
        Matrix.vecMulVec_apply,Pi.single_apply,Fin.castSucc_ne_last]
    · have h (f : Fin n) : (Pi.single f.castSucc 1 : Fin (n+1) → ℂ) e.castSucc=
          if f=e then 1 else 0 := by simp [Pi.single_apply,eq_comm]
      simp only [pathPhaseEdgeDiagonal,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,
        Matrix.vecMulVec_apply,h,Pi.single_apply,Fin.castSucc_ne_last,ite_false,zero_mul,add_zero,
        Matrix.diagonal_apply_eq,Fin.lastCases_castSucc,smul_eq_mul]
      rw [Finset.sum_eq_single e]
      · simp
      · intro f _ hf
        simp [hf]
      · simp
  · have h (a : Fin (n+1)) : (Pi.single a 1 : Fin (n+1) → ℂ) i*(Pi.single a 1 : Fin (n+1) → ℂ) j=0 := by
      by_cases hi : i=a
      · subst a
        simp [Pi.single_apply,Ne.symm hij]
      · simp [Pi.single_apply,hi]
    simp [pathPhaseEdgeDiagonal,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,
      Matrix.vecMulVec_apply,h,Matrix.diagonal_apply_ne _ hij]

end NHBandPoisson
