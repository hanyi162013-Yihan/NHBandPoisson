module

public import NHBandPoisson.ProfileDirectionalCurvature
public import NHBandPoisson.SimpleSpectrum

/-! At a fixed positive right-mass profile in the bulk, the Gaussian
constraint has a finite, positive Jacobian and is almost surely noncritical. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators ENNReal ComplexConjugate

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- The ordinary Jacobian normalization is finite and strictly positive
on every positive profile in the bulk. -/
theorem expectedInvariantJacobian_pos_ne_top (hW : 0<W) (hℓ : 3≤ℓ) (z : ℂ) (hz : ‖z‖≤1)
    (v : BandVector W ℓ) (hv : ∀ b,0<blockMass v b) :
    0<expectedInvariantJacobian z v ∧ expectedInvariantJacobian z v≠⊤ := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, ℓ=n+1 := ⟨ℓ-1,by omega⟩
  let a : Fin W := ⟨0,hW⟩
  let m := blockMass v (0 : Fin (n+1))
  let u : ℂ := ((Real.sqrt m:ℂ))⁻¹
  have hm : 0<m := hv 0
  have hu : u≠0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos hm).ne')
  let μ := blockMass (u • v)
  have hScale (k : Fin (n+1)) : μ k=‖u‖^2*blockMass v k := by
    unfold μ blockMass
    simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,Finset.mul_sum]
  have hμ (k : Fin (n+1)) : 0<μ k := by
    rw [hScale]
    exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hu)) (hv k)
  have hμ₀ : μ 0=1 := by
    rw [hScale]
    have hn : ‖u‖^2=m⁻¹ := by
      unfold u
      rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.sqrt_pos_of_pos hm),inv_pow,Real.sq_sqrt hm.le]
    rw [hn]
    exact inv_mul_cancel₀ hm.ne'
  let x (b : Fin n) := Real.log (μ b.succ)
  have hP : pinnedProfileMass x=μ := by
    funext b
    refine Fin.cases (?_ : (1:ℝ)=μ 0) (fun j ↦ ?_) b
    · exact hμ₀.symm
    · change Real.exp (Real.log (μ j.succ))=μ j.succ
      exact Real.exp_log (hμ _)
  rw [← expectedInvariantJacobian_smul z hu,expectedInvariantJacobian_eq_aligned z a,
    show blockMass (u • v)=pinnedProfileMass x from hP.symm,
    expectedInvariantJacobian_eq_alignedMinorExpansion 0 a z _ (pinnedProfileMass_pos x) rfl]
  exact ⟨ENNReal.ofReal_pos.mpr (div_pos (re_alignedMinorExpansion_pos hℓ a z hz x)
    (Finset.prod_pos fun b _ ↦ pinnedProfileMass_pos x b)),ENNReal.ofReal_ne_top⟩

private noncomputable def symbolicRegressedShift (v : BandVector W ℓ) (z : ℂ) :
    Matrix (Site W ℓ) (Site W ℓ) (MvPolynomial (DirectedEntry W ℓ) ℂ) :=
  let A := symbolicBandMatrix W ℓ
  let D := MvPolynomial.C (σ := DirectedEntry W ℓ)
  A + (∑ b : Fin ℓ, Matrix.of fun i j ↦
    if i.1=b then
      D (((directionLengthSq (keepBlocks (Adjacent b) v):ℂ)⁻¹) *
        conj (keepBlocks (Adjacent b) v j)) *
        (D (z*v i)-∑ c,A i c*D (v c))
    else 0) - Matrix.diagonal (fun _ ↦ D z)

private theorem symbolicRegressedShift_map_eval (v : BandVector W ℓ) (z : ℂ)
    (x : DirectedEntry W ℓ → ℂ) :
    (symbolicRegressedShift v z).map (MvPolynomial.eval x)=
      matrixRegression v (z • v) (assemble x)-z • 1 := by
  classical
  have hA (i j : Site W ℓ) : MvPolynomial.eval x (symbolicBandMatrix W ℓ i j)=assemble x i j :=
    congrArg (fun B : BandMatrix W ℓ ↦ B i j) (symbolicBandMatrix_map_eval x)
  have hCorr (b : Fin ℓ) (i j : Site W ℓ) :
      MvPolynomial.eval x
       (if i.1=b then MvPolynomial.C (((directionLengthSq (keepBlocks (Adjacent b) v):ℂ)⁻¹)*
          conj (keepBlocks (Adjacent b) v j)) *
           (MvPolynomial.C (z*v i)-∑ c,symbolicBandMatrix W ℓ i c*MvPolynomial.C (v c))
         else 0) = actionCorrectionTerm b v (z • v-(assemble x) *ᵥ v) i j := by
    by_cases h : i.1=b
    · simp only [h,ite_true,map_mul,map_sub,map_sum,MvPolynomial.eval_C,hA,
        actionCorrectionTerm,Matrix.vecMulVec_apply,Pi.smul_apply,Pi.sub_apply,keepBlocks,
        smul_eq_mul,Matrix.mulVec,dotProduct]
      ring
    · simp [h,actionCorrectionTerm,Matrix.vecMulVec_apply,keepBlocks]
  ext i j
  simp only [symbolicRegressedShift,matrixRegression,Matrix.map_apply,Matrix.add_apply,
    Matrix.sub_apply,Matrix.sum_apply,Matrix.of_apply,map_sub,map_add,map_sum,hA,hCorr]
  have hDiag : MvPolynomial.eval x (Matrix.diagonal (fun _ ↦ MvPolynomial.C z) i j)=
      (z • (1 : BandMatrix W ℓ)) i j := by
    by_cases h : i=j
    · subst j
      simp
    · simp [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]
  rw [hDiag]

theorem ae_regressedShift_charpoly_coeff_one_ne_zero (hW : 0<W) (hℓ : 3≤ℓ)
    (z : ℂ) (hz : ‖z‖≤1) (v : BandVector W ℓ) (hv : ∀ b,0<blockMass v b) :
    ∀ᵐ A ∂matrixLaw W ℓ, (matrixRegression v (z • v) A-z • 1).charpoly.coeff 1≠0 := by
  classical
  let P := (symbolicRegressedShift v z).charpoly.coeff 1
  have heval (x : DirectedEntry W ℓ → ℂ) :
      MvPolynomial.eval x P=(matrixRegression v (z • v) (assemble x)-z • 1).charpoly.coeff 1 := by
    unfold P
    rw [← Polynomial.coeff_map,← Matrix.charpoly_map,symbolicRegressedShift_map_eval]
  have hP : P≠0 := by
    intro h
    have hzero (x : DirectedEntry W ℓ → ℂ) :
        (matrixRegression v (z • v) (assemble x)-z • 1).charpoly.coeff 1=0 := by
      rw [← heval x,h,map_zero]
    let F (A : BandMatrix W ℓ) := ENNReal.ofReal (‖(matrixRegression v (z • v) A-z • 1).charpoly.coeff 1‖^2)
    have hF : Measurable F := ENNReal.measurable_ofReal.comp
      ((((continuous_charpoly_coeff 1).comp ((continuous_matrixRegression v (z • v)).sub continuous_const)).norm.pow 2).measurable)
    have h' := (expectedInvariantJacobian_pos_ne_top hW hℓ z hz v hv).1
    change 0<∫⁻ A,F A ∂matrixLaw W ℓ at h'
    rw [matrixLaw,lintegral_map hF (continuous_assemble W ℓ).measurable] at h'
    have hEq : (fun x ↦ F (assemble x))=fun _ ↦ 0 := by
      funext x
      simp [F,hzero x]
    rw [hEq,lintegral_zero] at h'
    exact (lt_irrefl 0) h'
  let : NullSingletonClass (entryLaw W) := entryLaw_nullSingletonClass hW
  rw [matrixLaw,(measurableEmbedding_assemble W ℓ).ae_map_iff]
  filter_upwards [ae_eval_ne_zero_pi (entryLaw W) P hP] with x hx
  rwa [← heval x]

end NHBandPoisson
