module

public import NHBandPoisson.CrossoverSchurPinRidge

/-! Preconditioning with a spectral floor leaves every squared singular value
above threshold unchanged. The resulting conditional determinant bound is
valid also when the central matrix has a kernel. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder NNReal ENNReal

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

def crossoverSchurPinGramEigenvalue (A : M) : I → ℝ :=
  (Matrix.posSemidef_self_mul_conjTranspose A).isHermitian.eigenvalues

def crossoverSchurPinFlooredProduct (A : M) (η : ℝ) : ℝ :=
  ∏ i, max (crossoverSchurPinGramEigenvalue A i) (η^2)

theorem exists_crossoverSchurPinSpectralFloor (A : M) {η : ℝ} (hη : 0 < η) :
    ∃ B : M, IsUnit B.det ∧ ‖B.det‖^2 = crossoverSchurPinFlooredProduct A η ∧
      crossoverSchurPinHS (B⁻¹*A) ≤ Real.sqrt (Fintype.card I:ℝ) ∧ ‖B⁻¹‖ ≤ η⁻¹ := by
  let h := (Matrix.posSemidef_self_mul_conjTranspose A).isHermitian
  let U := h.eigenvectorUnitary.val
  let e := crossoverSchurPinGramEigenvalue A
  let f (i : I) := max (e i) (η^2)
  let K (g : I → ℝ) := U*Matrix.diagonal (fun i ↦ (g i:ℂ))*Uᴴ
  have hU : U*Uᴴ=1 := Unitary.mul_star_self_of_mem h.eigenvectorUnitary.property
  have hu : IsUnit U := Unitary.isUnit_coe
  have hSp : A*Aᴴ=K e := by
    simpa only [Unitary.conjStarAlgAut_apply,Function.comp_def,Unitary.coe_star,Matrix.star_eq_conjTranspose,
      RCLike.ofReal_eq_complex_ofReal,K,e,crossoverSchurPinGramEigenvalue,U,h] using h.spectral_theorem
  have hScalar : (η^2:ℝ) • (1:M) = K (fun _ ↦ η^2) := by
    have hdiag : Matrix.diagonal (fun _ : I ↦ ((η^2:ℝ):ℂ)) = (η^2:ℝ) • (1:M) := by
      ext i j
      by_cases hij : i=j <;> simp [hij]
    simp only [K,hdiag,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hU]
  have hMono (f₁ f₂ : I → ℝ) (hle : ∀ i,f₁ i ≤ f₂ i) : (K f₂-K f₁).PosSemidef := by
    have hd : (Matrix.diagonal (fun i ↦ (f₂ i:ℂ)-(f₁ i:ℂ))).PosSemidef :=
      Matrix.PosSemidef.diagonal (fun i ↦ sub_nonneg.mpr (Complex.real_le_real.mpr (hle i)))
    simpa only [K,← Matrix.sub_mul,← Matrix.mul_sub,Matrix.diagonal_sub] using
      hd.mul_mul_conjTranspose_same U
  have hG : (K f).PosDef := by
    change (U*_*star U).PosDef
    apply hu.posDef_star_right_conjugate_iff.mpr
    apply Matrix.PosDef.diagonal
    intro i
    exact Complex.zero_lt_real.mpr (lt_of_lt_of_le (sq_pos_of_pos hη) (le_max_right (e i) (η^2)))
  obtain ⟨B,hB,hDet,hNorm,hInv⟩ := exists_crossoverSchurPinGramMajorant A (K f) hη hG
    (hSp ▸ hMono e f (fun i ↦ le_max_left _ _))
    (hScalar ▸ hMono (fun _ ↦ η^2) f (fun i ↦ le_max_right _ _))
  have hdetU : U.det*Uᴴ.det=1 := by rw [← Matrix.det_mul,hU,Matrix.det_one]
  refine ⟨B,hB,hDet.trans ?_,hNorm,hInv⟩
  simp only [K,Matrix.det_mul,mul_right_comm U.det _ Uᴴ.det,hdetU,one_mul,Matrix.det_diagonal,
    ← Complex.ofReal_prod,Complex.ofReal_re,crossoverSchurPinFlooredProduct,e,f]

/-- Squared canonical determinant tail without an invertibility hypothesis
on the central special matrix. The prefactor on the right is
the product of its spectrally floored Gram eigenvalues. -/
theorem setLIntegral_canonicalRankTwo_special_pin_tail_spectralFloor {l : ℕ} (hL : 3 ≤ l+1)
    (x : GinibreHermitianComponent 2 → RingIncrements (l+1)) {W : ℝ} (hW : 0 < W)
    (z : Fin 2 → ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) (X : Fin (l+1) → Matrix (Fin 2) (Fin 2) ℂ)
    (Y : Fin (l+1) → ComplexUnitary (Fin 2)) {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η) :
    let F := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    let Q := ginibreGramBlockAmplitude F
    let U := ginibreGramBlockComplement F
    let H : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;0,0]
    let P := ginibreRingPhysicalSchurCost x H
    let C := crossoverSchurPinSpecialMatrix z A Q U X Y
    (∫⁻ u in {v : ℂ | R < ‖v‖}, ENNReal.ofReal (‖ginibreRingSpecialRadialFactor z (A+u • H) Q U X Y‖^2)
      ∂circularGaussian (Real.toNNReal ((2*(W*P))⁻¹))) ≤
      ENNReal.ofReal (2*crossoverSchurPinFlooredProduct C η*
        Real.exp (64*(l:ℝ)/(3*W)*η⁻¹^2-W*P*R^2/2)) := by
  intro F Q U H P C
  obtain ⟨B,hB,hD,hNorm,hInv⟩ := exists_crossoverSchurPinSpectralFloor C hη
  have hh := setLIntegral_canonicalRankTwo_special_pin_tail_preconditioned hL x hW z A X Y B hB hR hNorm
  apply hh.trans
  apply ENNReal.ofReal_le_ofReal
  rw [← hD]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  apply sub_le_sub_right
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hInv 2) (by positivity)

end NHBandPoisson
