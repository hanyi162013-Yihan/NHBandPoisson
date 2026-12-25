module

public import NHBandPoisson.CrossoverCanonicalRankTwoPinTail
public import NHBandPoisson.GinibreFrameMassNormalization

/-! Adding a positive scalar to the Gram matrix gives a canonical
preconditioner at every matrix, including a singular base determinant. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder NNReal ENNReal

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

def crossoverSchurPinRidgeGram (A : M) (η : ℝ) : M := A*Aᴴ + (η^2:ℝ) • (1:M)

/-- Any positive Gram majorant with a spectral floor supplies a preconditioner. -/
theorem exists_crossoverSchurPinGramMajorant (A G : M) {η : ℝ} (hη : 0 < η)
    (hG : G.PosDef) (hA : (G-A*Aᴴ).PosSemidef) (hFloor : (G-(η^2:ℝ) • 1).PosSemidef) :
    ∃ B : M, IsUnit B.det ∧ ‖B.det‖^2 = G.det.re ∧
      crossoverSchurPinHS (B⁻¹*A) ≤ Real.sqrt (Fintype.card I:ℝ) ∧ ‖B⁻¹‖ ≤ η⁻¹ := by
  let B := CFC.sqrt G
  have hB : B.PosDef := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).posDef_iff_isUnit.mpr
    ((CFC.isUnit_sqrt_iff G hG.posSemidef.nonneg).mpr hG.isUnit)
  have hi : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit
  have hs : B*B = G := CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg
  have hd : ‖B.det‖^2 = G.det.re := by rw [← hs,← det_re_adjoint_mul_self,hB.isHermitian.eq]
  let V := B⁻¹*A
  let T := (η:ℂ) • B⁻¹
  have hT : T*Tᴴ = (η^2:ℝ) • (B⁻¹*(B⁻¹)ᴴ) := by
    change ((η:ℂ) • B⁻¹)*((η:ℂ) • B⁻¹)ᴴ = (((η^2:ℝ):ℂ) • (B⁻¹*(B⁻¹)ᴴ))
    simp only [Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,pow_two,Complex.ofReal_mul]
  have hId : B⁻¹ * G * (B⁻¹)ᴴ = 1 := by
    rw [← hs,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hi,Matrix.one_mul,hB.inv.isHermitian.eq,
      Matrix.mul_nonsing_inv _ hi]
  have hV : ((1:M)-V*Vᴴ).PosSemidef := by
    have hh := hA.mul_mul_conjTranspose_same B⁻¹
    rwa [Matrix.mul_sub,Matrix.sub_mul,hId,
      show B⁻¹*(A*Aᴴ)*(B⁻¹)ᴴ = V*Vᴴ by simp only [V,Matrix.conjTranspose_mul,Matrix.mul_assoc]] at hh
  have hSub : ((1:M)-T*Tᴴ).PosSemidef := by
    have hh := hFloor.mul_mul_conjTranspose_same B⁻¹
    rwa [Matrix.mul_sub,Matrix.sub_mul,hId,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,← hT] at hh
  refine ⟨B,hi,hd,?_,?_⟩
  · apply Real.sqrt_le_sqrt
    rw [ginibreComplexFrobeniusSq_eq_trace_re,Matrix.trace_mul_comm]
    have htrace := (Complex.nonneg_iff.mp hV.trace_nonneg).1
    rw [Matrix.trace_sub,Complex.sub_re,Matrix.trace_one,Complex.natCast_re] at htrace
    exact sub_nonneg.mp htrace
  · have hle : T*Tᴴ ≤ (1:M) := sub_nonneg.mp hSub.nonneg
    have hn : ‖T*Tᴴ‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _
      (Matrix.posSemidef_self_mul_conjTranspose T).nonneg).mpr hle
    have ht := Matrix.l2_opNorm_conjTranspose_mul_self Tᴴ
    rw [Matrix.conjTranspose_conjTranspose,Matrix.l2_opNorm_conjTranspose] at ht
    have hnorm : ‖T‖ ≤ 1 := by nlinarith only [ht,hn,sq_nonneg (‖T‖-1)]
    change ‖(η:ℂ) • B⁻¹‖ ≤ 1 at hnorm
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hη.le] at hnorm
    rw [show η⁻¹ = 1/η by ring,le_div_iff₀ hη,mul_comm]
    exact hnorm

/-- Ridge preconditioning controls the mean singular energy of the
left-normalized base and the operator norm of its inverse. -/
theorem exists_crossoverSchurPinRidge (A : M) {η : ℝ} (hη : 0 < η) :
    ∃ B : M, IsUnit B.det ∧ ‖B.det‖^2 = (crossoverSchurPinRidgeGram A η).det.re ∧
      crossoverSchurPinHS (B⁻¹*A) ≤ Real.sqrt (Fintype.card I:ℝ) ∧ ‖B⁻¹‖ ≤ η⁻¹ := by
  have hpos : ((η^2:ℝ) • (1:M)).PosDef := Matrix.PosDef.one.smul (sq_pos_of_pos hη)
  have hA := Matrix.posSemidef_self_mul_conjTranspose A
  apply exists_crossoverSchurPinGramMajorant A _ hη (hpos.posSemidef_add hA)
  · simpa only [crossoverSchurPinRidgeGram,add_sub_cancel_left] using hpos.posSemidef
  · simpa only [crossoverSchurPinRidgeGram,add_sub_cancel_right] using hA

/-- Squared canonical determinant tail without an invertibility hypothesis
on the central special matrix. The sole determinant on the right is that
of its positive ridge Gram. -/
theorem setLIntegral_canonicalRankTwo_special_pin_tail_ridge {l : ℕ} (hL : 3 ≤ l+1)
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
      ENNReal.ofReal (2*(crossoverSchurPinRidgeGram C η).det.re*
        Real.exp (64*(l:ℝ)/(3*W)*η⁻¹^2-W*P*R^2/2)) := by
  intro F Q U H P C
  obtain ⟨B,hB,hD,hNorm,hInv⟩ := exists_crossoverSchurPinRidge C hη
  have hh := setLIntegral_canonicalRankTwo_special_pin_tail_preconditioned hL x hW z A X Y B hB hR hNorm
  apply hh.trans
  apply ENNReal.ofReal_le_ofReal
  rw [← hD]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  apply sub_le_sub_right
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hInv 2) (by positivity)

end NHBandPoisson
