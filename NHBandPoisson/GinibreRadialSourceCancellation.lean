module

public import NHBandPoisson.GinibreMicroscopicSourceHeatComparison
public import NHBandPoisson.GinibreTangentPhysicalSchurWeight

/-! The scalar factor extracted from the positive Schur weight and the
radial prefactor cancel exactly at the moving microscopic source. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin k
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ

set_option maxHeartbeats 3500000 in
theorem ginibreRingRadialReplacementPrefactor_centered
    (W : ℝ) (n : ℕ) (a : ℂ) (v : F→ℂ) (Y : J→ComplexUnitary F) :
    let N := W*(l+1:ℝ)
    let z (j : F) := a+((Real.sqrt N)⁻¹:ℝ)*v j
    let D := Matrix.diagonal v
    let Γ (i : J) := ginibreRingRadialAngularFactor Y i
    let Q := (W:ℂ)*(‖a‖^2:ℝ)*((k:ℂ)*(l+1:ℂ))+
      (Real.sqrt N:ℂ)*(star a*D.trace+a*star D.trace)
    Complex.exp (-Q)*ginibreRingRadialReplacementPrefactor W n z Y =
      ((ginibreWishartTiltMass W k n).toReal:ℂ)^(l+1)*
      (∏ i : J,(Γ i).det^n*Complex.exp ((W:ℂ)*(‖a‖^2:ℝ)*((Γ i)⁻¹-1).trace))*
      Complex.exp (ginibreCenteredMicroscopicTrace a v W Y) := by
  intro N z D Γ Q
  let A (i : J) := (ginibreRingRadialShift z Y i).trace
  let B (i : J) := ((Γ i)⁻¹).trace
  let b := (Real.sqrt N:ℂ)*(star a*D.trace+a*star D.trace)
  let q := (‖a‖^2:ℝ)
  let m := ((ginibreWishartTiltMass W k n).toReal:ℂ)
  let E := ginibreCenteredMicroscopicTrace a v W Y
  have hE : E=(W:ℂ)*(∑ i,A i)-(W:ℂ)*(q:ℂ)*(∑ i,B i)-b := by
    unfold E ginibreCenteredMicroscopicTrace
    change (W:ℂ)*(∑ i : J, (A i - (q:ℂ)*B i))-b=_
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    ring
  have hTr (i : J) : ((Γ i)⁻¹-1).trace=B i-(k:ℂ) := by
    simp only [Matrix.trace_sub,Matrix.trace_one,Fintype.card_fin,B]
  have hSum : (∑ i : J,(W:ℂ)*(q:ℂ)*((Γ i)⁻¹-1).trace)=
      (W:ℂ)*(q:ℂ)*(∑ i,B i)-(W:ℂ)*(q:ℂ)*((k:ℂ)*(l+1:ℂ)) := by
    simp only [hTr,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring
  have hExp : -Q+(∑ i : J,(W:ℂ)*A i) =
      (∑ i : J,(W:ℂ)*(q:ℂ)*((Γ i)⁻¹-1).trace)+E := by
    rw [← Finset.mul_sum,hSum,hE]
    change -((W:ℂ)*(q:ℂ)*((k:ℂ)*(l+1:ℂ))+b)+(W:ℂ)*(∑ i,A i)=_
    ring
  change Complex.exp (-Q)*((∏ i : J,(Γ i).det^n)*∏ i : J,m*Complex.exp ((W:ℂ)*A i)) =
    m^(l+1)*(∏ i : J,(Γ i).det^n*Complex.exp ((W:ℂ)*(q:ℂ)*((Γ i)⁻¹-1).trace))*Complex.exp E
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← Complex.exp_sum,← Complex.exp_sum]
  calc
    _ = m^(l+1)*(∏ i : J,(Γ i).det^n)*
        (Complex.exp (-Q)*Complex.exp (∑ i : J,(W:ℂ)*A i)) := by ring
    _ = _ := by rw [← Complex.exp_add,hExp,Complex.exp_add]; ring

set_option maxHeartbeats 4200000 in
theorem ginibreMicroscopicSchur_linear_exponent_eq
    (W : ℝ) (hW : 0<W) (l : ℕ) (a : ℂ) (v : F→ℂ) (t : FlagLowerEntry k→ℂ) :
    let N := W*(l+1:ℝ)
    let ε := ((Real.sqrt N)⁻¹:ℝ)
    let T := schurFlagUpperOfSpectral (fun j ↦ (ε:ℂ)*v j) t
    let D := Matrix.diagonal v
    (W:ℂ)*((2*((((l+1:ℕ):ℂ))*a*star T.trace).re:ℝ):ℂ)=
      (Real.sqrt N:ℂ)*(star a*D.trace+a*star D.trace) := by
  intro N ε T D
  have hTr : T.trace=(ε:ℂ)*D.trace := by
    simp only [T,D,Matrix.trace,schurFlagUpperOfSpectral_diag,Matrix.diag_apply,
      Matrix.diagonal_apply_eq,Finset.mul_sum]
  have hScale : W*(l+1:ℝ)*ε=Real.sqrt N := by
    have hN : 0<N := mul_pos hW (by positivity)
    change N*(Real.sqrt N)⁻¹=_
    calc
      N*(Real.sqrt N)⁻¹=(Real.sqrt N)^2*(Real.sqrt N)⁻¹ :=
        congrArg (fun u : ℝ ↦ u*(Real.sqrt N)⁻¹) (Real.sq_sqrt hN.le).symm
      _ = Real.sqrt N := by
        rw [pow_two,mul_assoc,mul_inv_cancel₀ (Real.sqrt_pos.mpr hN).ne',mul_one]
  have hCast : ((l+1:ℕ):ℂ)=(((l+1:ℝ)):ℂ) := by push_cast; rfl
  have hScale' : (W:ℂ)*((l+1:ℕ):ℂ)*(ε:ℂ)=(Real.sqrt N:ℂ) := by
    rw [hCast,← Complex.ofReal_mul,← Complex.ofReal_mul,hScale]
  let b := a*star D.trace
  have hRe : ((2*b.re:ℝ):ℂ)=star b+b := by
    apply Complex.ext <;> simp [two_mul]
  have hStar : star b=star a*D.trace := by simp [b,star_mul,mul_comm]
  have hStarReal : star (ε:ℂ)=(ε:ℂ) := Complex.conj_ofReal ε
  rw [hTr,star_mul,hStarReal]
  change (W:ℂ)*((2*((((l+1:ℕ):ℂ))*a*(((star D.trace)*((ε:ℝ):ℂ)))).re:ℝ):ℂ)=_
  have hL : ((l+1:ℕ):ℂ)*a*(star D.trace*(ε:ℂ))=(((l+1:ℝ)*ε:ℝ):ℂ)*b := by
    rw [Complex.ofReal_mul,← hCast]
    unfold b
    ring
  rw [hL,Complex.re_ofReal_mul]
  have hMove : (2*((l+1:ℝ)*ε*b.re):ℝ)=((l+1:ℝ)*ε)*(2*b.re) := by ring
  rw [hMove,Complex.ofReal_mul,Complex.ofReal_mul,← hCast,← mul_assoc,← mul_assoc,hScale',hRe,hStar]

end NHBandPoisson
