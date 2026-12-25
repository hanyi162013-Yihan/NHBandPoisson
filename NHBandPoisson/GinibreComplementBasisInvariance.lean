module

public import NHBandPoisson.GinibreFlavorBasis
public import NHBandPoisson.GinibreProjectedFlagInvariance
public import NHBandPoisson.SchurFlagCoordinateFrameExtension

/-! Complementary bases of the same amplitude frame give the same dual determinant. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {I P S : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P] [Fintype S]
  {k : ℕ}

omit [DecidableEq I] in
theorem ginibreProjectedFlagDualMatrix_det_complementUnitary
    (E Λ : S → Matrix I I ℂ) (Q : Matrix I (Fin k) ℂ) (U : Matrix I P ℂ)
    (T : ComplexUnitary P) (A : Matrix (Fin k) (Fin k) ℂ) (z : Fin k → ℂ)
    (ξ : S × (Fin k × Fin k) → ℂ) :
    (ginibreProjectedFlagDualMatrix E Λ Q (U*T.val) A z ξ).det =
      (ginibreProjectedFlagDualMatrix E Λ Q U A z ξ).det := by
  have hD : ginibreProjectedFlagMean E Λ Q (U*T.val) A =
      T.valᴴ * ginibreProjectedFlagMean E Λ Q U A * T.val := by
    simp only [ginibreProjectedFlagMean,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have hE (i : S) : (U*T.val)ᴴ * E i * (U*T.val) = T.valᴴ * (Uᴴ*E i*U) * T.val := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have hB (i : S) : flagComplementCovariance (Λ i) Q (U*T.val) =
      T.valᴴ * flagComplementCovariance (Λ i) Q U * T.val := by
    simp only [flagComplementCovariance,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  simp only [ginibreProjectedFlagDualMatrix,hD,hE,hB]
  exact det_ginibreDualityFlavorCovarianceMatrix_changeBasis T _ _ _ _ _

omit [Fintype S] in
theorem exists_unitary_change_schurFlagComplement
    (e : I ≃ Fin k ⊕ P) (Q : Matrix I (Fin k) ℂ) (U V : Matrix I P ℂ)
    (hU : (Matrix.fromCols Q U)ᴴ * Matrix.fromCols Q U = 1)
    (hV : (Matrix.fromCols Q V)ᴴ * Matrix.fromCols Q V = 1) :
    ∃ T : ComplexUnitary P, U*T.val = V := by
  have hFull : Matrix.fromCols Q U * (Matrix.fromCols Q U)ᴴ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv e).mpr hU
  rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromCols_mul_fromRows] at hFull
  rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromRows_mul_fromCols] at hV
  have hQ : Qᴴ*V = 0 := by
    ext i j
    have h := congrFun (congrFun hV (.inl i)) (.inr j)
    simpa only [Matrix.fromBlocks_apply₁₂,Matrix.one_apply,Sum.inl_ne_inr,ite_false,Matrix.zero_apply] using h
  have hV' : Vᴴ*V = 1 := by
    ext i j
    have h := congrFun (congrFun hV (.inr i)) (.inr j)
    simpa only [Matrix.fromBlocks_apply₂₂,Matrix.one_apply,Sum.inr.injEq] using h
  have hRange : U*(Uᴴ*V) = V := by
    have h := congrArg (fun A : Matrix I I ℂ ↦ A*V) hFull
    simpa only [Matrix.add_mul,Matrix.mul_assoc,hQ,Matrix.mul_zero,zero_add,Matrix.one_mul] using h
  let T := Uᴴ*V
  have hT : Tᴴ*T = 1 := by
    simp only [T,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,hRange,hV']
  refine ⟨⟨T,Matrix.mem_unitaryGroup_iff.mpr ((Matrix.mul_eq_one_comm_of_equiv (Equiv.refl P)).mp hT)⟩,?_⟩
  exact hRange

theorem ginibreProjectedFlagDualMatrix_det_sameFrame
    (e : I ≃ Fin k ⊕ P) (E Λ : S → Matrix I I ℂ) (Q : Matrix I (Fin k) ℂ)
    (U V : Matrix I P ℂ)
    (hU : (Matrix.fromCols Q U)ᴴ * Matrix.fromCols Q U = 1)
    (hV : (Matrix.fromCols Q V)ᴴ * Matrix.fromCols Q V = 1)
    (A : Matrix (Fin k) (Fin k) ℂ) (z : Fin k → ℂ) (ξ : S × (Fin k × Fin k) → ℂ) :
    (ginibreProjectedFlagDualMatrix E Λ Q V A z ξ).det =
      (ginibreProjectedFlagDualMatrix E Λ Q U A z ξ).det := by
  obtain ⟨T,hT⟩ := exists_unitary_change_schurFlagComplement e Q U V hU hV
  rw [← hT,ginibreProjectedFlagDualMatrix_det_complementUnitary]

end NHBandPoisson
