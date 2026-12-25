module

public import NHBandPoisson.RevisedRingGamma

/-! Block unitary invariance and passage to the pinned logarithmic profile
for the full adjacency mark, including off-diagonal blocks. -/

@[expose] public noncomputable section

open Matrix Finset MeasureTheory
open scoped ENNReal

namespace NHBandPoisson.RevisedRing

variable {W n : ℕ}

theorem gamma_blocks (S : BandMatrix W n) :
    gammaAdjugateNumerator Adjacent S =
      (∑ b, ∑ c, if Adjacent b c then matrixSquareMass (extractBlock S.adjugate c b) else 0) /
        (3 * (W:ℝ)) := by
  have he (i : Site W n) : ∑ j : AdjacentRowColumns Adjacent i, ‖S.adjugate j.val i‖^2 =
      ∑ j : Site W n, if Adjacent i.1 j.1 then ‖S.adjugate j i‖^2 else 0 := by
    have h := sum_subtype_eq_sum_filter (s := univ) (p := fun j : Site W n ↦ Adjacent i.1 j.1)
      (fun j ↦ ‖S.adjugate j i‖^2)
    rw [sum_filter,subtype_univ] at h
    exact h
  unfold gammaAdjugateNumerator
  simp_rw [he,Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun b _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ ↦ ?_
  by_cases h : Adjacent b c
  · simp only [h,ite_true]; rfl
  · simp [h]

theorem gamma_unitary (U : Fin n → Matrix (Fin W) (Fin W) ℂ) (hU : ∀ b, U b*(U b)ᴴ=1)
    (S : BandMatrix W n) :
    gammaAdjugateNumerator Adjacent (diagonalBlockMatrix U*S*(diagonalBlockMatrix U)ᴴ)=
      gammaAdjugateNumerator Adjacent S := by
  have hU' b : (U b)ᴴ * U b = 1 := mul_eq_one_comm.mp (hU b)
  rw [gamma_blocks,gamma_blocks,adjugate_unitary_conjugation _ _
    (diagonalBlockMatrix_mul_conjTranspose U hU)]
  congr 1
  refine sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ ?_
  rw [diagonalBlockMatrix_conjTranspose,extractBlock_mul_diagonalBlockMatrix,
    extractBlock_diagonalBlockMatrix_mul,matrixSquareMass_mul_unitaryAdjoint _ (hU' b),
    matrixSquareMass_unitary_mul _ (hU' c)]

theorem gammaAverage_unitary (U : Fin n → Matrix (Fin W) (Fin W) ℂ) (hU : ∀ b, U b*(U b)ᴴ=1)
    (z : ℂ) (v : BandVector W n) :
    gammaAverage z (diagonalBlockMatrix U *ᵥ v) = gammaAverage z v := by
  let D := diagonalBlockMatrix U
  let C (A : BandMatrix W n) := D*A*Dᴴ
  have hm : MeasurePreserving C (matrixLaw W n) (matrixLaw W n) :=
    ⟨((continuous_const.mul continuous_id).mul continuous_const).measurable,
      matrixLaw_map_diagonalBlock_conjugation U hU⟩
  have hD : D*Dᴴ=1 := diagonalBlockMatrix_mul_conjTranspose U hU
  have hU' b : (U b)ᴴ * U b = 1 := mul_eq_one_comm.mp (hU b)
  rw [gammaAverage,← hm.lintegral_comp (measurable_gamma_regression z (D *ᵥ v))]
  apply lintegral_congr
  intro A
  change ENNReal.ofReal (gammaAdjugateNumerator Adjacent
    (matrixRegression (D *ᵥ v) (z • (D *ᵥ v)) (D*A*Dᴴ)-z • 1))=_
  rw [← Matrix.mulVec_smul,matrixRegression_diagonalBlock_conjugation U hU']
  have hShift (B : BandMatrix W n) : D*B*Dᴴ-z • 1=D*(B-z • 1)*Dᴴ := by
    rw [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hD]
  rw [hShift,gamma_unitary U hU]

theorem gammaAverage_log (z : ℂ) (a : Fin W) (v : BandVector W (n+1))
    (hv : ∀ b, 0 < blockMass v b) :
    gammaAverage z v = gammaAverage z (alignedVector a (pinnedProfileMass (logMassProfile v))) := by
  let m := blockMass v 0
  let c : ℂ := ((Real.sqrt m : ℂ))⁻¹
  have hm : 0 < m := hv 0
  have hms : 0 < Real.sqrt m := Real.sqrt_pos_of_pos hm
  have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hms.ne')
  have he : gammaAverage z (c • v) = gammaAverage z v := by
    unfold gammaAverage
    simp_rw [smul_comm z c v,matrixRegression_smul hc]
  have hmass : blockMass (c • v) = pinnedProfileMass (logMassProfile v) := by
    have hcoeff : ‖c‖ ^ 2 = m⁻¹ := by
      unfold c
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hms, inv_pow, Real.sq_sqrt hm.le]
    funext b
    rw [blockMass_smul, hcoeff]
    refine Fin.cases ?_ (fun j ↦ ?_) b
    · exact inv_mul_cancel₀ hm.ne'
    · simp only [pinnedProfileMass, Fin.cons_succ, logMassProfile, Real.exp_sub,
        Real.exp_log (hv _), div_eq_mul_inv]
      exact mul_comm _ _
  obtain ⟨U,hU,_,hUv⟩ := exists_diagonalBlock_mulVec_eq_aligned a (c • v)
  rw [← hmass,← hUv,gammaAverage_unitary U hU,he]

end NHBandPoisson.RevisedRing
