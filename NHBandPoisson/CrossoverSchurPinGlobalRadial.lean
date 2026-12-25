module

public import NHBandPoisson.CrossoverSchurPinRadialProduct
public import NHBandPoisson.CrossoverSchurPinRadialTrace

/-! A product of fixed-degree radial polynomials bounds the central
floor mass globally, including arbitrarily large radii. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

namespace NHBandPoisson

local notation "F" => Fin 2
local notation "M" => Matrix F F ℂ
local notation "J[" l "]" => Fin (l+1)

theorem det_re_one_add_gram_two_le (R : M) :
    (1+R*Rᴴ).det.re ≤ ((2+ginibreComplexFrobeniusSq R)/2)^2 := by
  let A := 1+R*Rᴴ
  have hA : A.PosSemidef := Matrix.PosSemidef.one.add (Matrix.posSemidef_self_mul_conjTranspose R)
  let T := CFC.sqrt A
  have h : Tᴴ*T=A := by
    rw [show Tᴴ=T from (CFC.sqrt_nonneg A).isSelfAdjoint]
    exact CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hh := norm_det_sq_le_meanGramTrace_pow T (by decide)
  rw [← det_re_adjoint_mul_self,h] at hh
  simpa only [Fintype.card_fin,Nat.cast_ofNat,A,Matrix.trace_add,Complex.add_re,Matrix.trace_one,Complex.natCast_re,
    ginibreComplexFrobeniusSq_eq_trace_re,Matrix.trace_mul_comm R Rᴴ,show (2:ℂ).re=2 by norm_num] using hh

theorem crossoverSchurPinBlockProduct_le_global_radial {l : ℕ} (hL : 3≤l+1) (z : F → ℂ) (A : M)
    (Q : Matrix (J[l]×F) F ℂ) (U : Matrix (J[l]×F) (Fin (2*l)) ℂ) (R : J[l] → M) (Y : J[l] → ComplexUnitary F)
    (hU : Uᴴ*U=1) (hAll : U*Uᴴ+Q*Qᴴ=1)
    (hCov : ∀ i : J[l], (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q).PosDef)
    {η : ℝ} (hη : η^2≤1/4) (hCap : η^2≤Real.exp (-1)) :
    crossoverSchurPinBlockProduct (crossoverSchurPinSpecialMatrix z A Q U R Y) η ≤
      256*∏ i, crossoverSchurPinRadialPolynomial (R i) := by
  let C := crossoverSchurPinSpecialMatrix z A Q U R Y
  let B := C.toBlocks₁₂
  let Z := C.toBlocks₂₁
  let V (i : J[l]) := flagComplementCovariance (ginibreRingAmplitudeActive i) Q U
  obtain ⟨_,_,hV,hSum⟩ := crossoverSchurPin_frame_weights hL Q U hU hCov
  change ((1:Matrix (Fin (2*l)) (Fin (2*l)) ℂ)-∑ i, V i).PosSemidef at hSum
  have hBot : Z = ∑ i, V i ⊗ₖ (Y i).valᴴ := by
    ext p q
    simp only [C,Z,crossoverSchurPinSpecialMatrix,ginibreFormalSpecialMatrix,Matrix.toBlocks_fromBlocks₂₁,
      Matrix.of_apply,RingHom.id_apply,Matrix.sum_apply,Matrix.kroneckerMap_apply,V]
  have hZ : crossoverSchurPinFlooredProduct Z η ≤ 1 := by
    apply (crossoverSchurPinFlooredProduct_le_exp_trace _ hCap).trans
    apply Real.exp_le_one_iff.mpr
    rw [hBot]
    have hh := ginibreComplexFrobeniusSq_subunital_flavor_sum V (fun i ↦ (Y i).valᴴ) hV hSum
    have hFY (i : J[l]) : ginibreComplexFrobeniusSq (Y i).valᴴ=2 := by simp [ginibreComplexFrobeniusSq_eq_trace_re,complexUnitary_mul_conjTranspose]
    simp_rw [hFY] at hh
    rw [← Finset.sum_mul] at hh
    have hn := (Complex.nonneg_iff.mp hSum.trace_nonneg).1
    simp only [Matrix.trace_sub,Matrix.trace_one,Complex.sub_re,Complex.natCast_re,Fintype.card_fin,Matrix.trace_sum,Complex.re_sum] at hn
    simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    push_cast at hn
    linarith
  have hf : 0≤crossoverSchurPinFlooredProduct B η := Finset.prod_nonneg (fun _ _ ↦ le_max_of_le_right (sq_nonneg _))
  apply (mul_le_of_le_one_right hf hZ).trans
  apply (crossoverSchurPinFlooredProduct_le_gramDet B hη).trans
  let a (i : J[l]) := (2+ginibreComplexFrobeniusSq (R i))/2
  have hpos (i : J[l]) : 0≤(1+R i*(R i)ᴴ).det.re :=
    (Complex.nonneg_iff.mp ((Matrix.PosSemidef.one.add (Matrix.posSemidef_self_mul_conjTranspose (R i))).det_nonneg)).1
  have hd : (1+B*Bᴴ).det.re ≤ ∏ i, (a i)^4 := by
    apply (det_re_crossoverSchurPin_top_gram_le z A Q U R Y hAll).trans
    apply Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _)
    intro i _
    exact (pow_le_pow_left₀ (hpos i) (det_re_one_add_gram_two_le (R i)) 2).trans_eq (by dsimp [a];ring)
  have hdp := (Complex.nonneg_iff.mp ((Matrix.PosSemidef.one.add (Matrix.posSemidef_self_mul_conjTranspose B)).det_nonneg)).1
  apply (pow_le_pow_left₀ (div_nonneg hdp (by positivity)) (div_le_div_of_nonneg_right hd (by positivity)) 2).trans_eq
  have hCard : Fintype.card (Fin (2*l) × F)=4*l := by simp; omega
  rw [hCard,div_pow,← Finset.prod_pow]
  have he (i : J[l]) : (a i^4)^2=(2:ℝ)^8*crossoverSchurPinRadialPolynomial (R i) := by dsimp [a,crossoverSchurPinRadialPolynomial];ring
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_succ,← pow_mul,← pow_mul,
    show 8*l=4*l*2 by omega,mul_assoc,mul_left_comm]
  field_simp
  ring

end NHBandPoisson
