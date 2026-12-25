module

public import NHBandPoisson.CrossoverArcCompanionRegularRadial
public import NHBandPoisson.CrossoverArcScalarRegularGauge

/-! The exact ordinary radial moments leave the arc occupation after the
spatial pin energy and analytic companion gauge cancel. -/

@[expose] public noncomputable section

open scoped ComplexConjugate

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "Prev" => Equiv.symm (finRotate (l+1))

theorem norm_crossoverArcIntegratedOrdinaryExponent_sub_quadratic_le
    (W : ℕ) (A : Finset J) (a : J→ℂ) (ε w : ℂ) (s y : J→ℝ)
    (hs : ∀ i,0<s i) {B δ χ : ℝ}
    (hε : (W:ℝ)*(l+1:ℝ)*‖ε‖^2=1) (hB : ∀ i,‖a i‖≤B)
    (hb : ∀ i,|logMassIncrements (Real.log ∘ s) i|≤δ)
    (hy : ∀ i,‖(crossoverRankOneAngularFactor (y (Prev i)) (y i))⁻¹-1‖≤χ) :
    let c (i : J) := a i+(if i∈A then w else 0)
    let S := ∑ i : J,(W:ℂ)*(‖ε*c i‖^2:ℝ)/crossoverRankOneAngularFactor (y (Prev i)) (y i)
    let P := crossoverArcSpatialBlockPinAction W (fun i ↦ ε*a i) s
    let G := 2*(w*conj ((∑ i∈A,a i)/(l+1:ℂ))).re
    let q := ((A.card:ℝ)/(l+1:ℝ))*‖w‖^2
    ‖S-(P:ℂ)-(G:ℂ)-(q:ℂ)‖≤χ*(B+‖w‖)^2+(Real.exp δ-Real.exp (-δ))*B^2 := by
  intro c S P G q
  let L := (l+1:ℝ)
  let b := B+‖w‖
  let T (i : J) := crossoverRankOneAngularFactor (y (Prev i)) (y i)
  let U := (∑ i : J,‖c i‖^2)/L
  let V := (∑ i : J,‖a i‖^2)/L
  have hL : 0<L := by unfold L; positivity
  have hB₀ : 0≤B := (norm_nonneg _).trans (hB 0)
  have hχ : 0≤χ := (norm_nonneg _).trans (hy 0)
  have hC (i : J) : ‖c i‖≤b := by
    unfold c b
    split_ifs
    · exact (norm_add_le _ _).trans (add_le_add_left (hB i) _)
    · rw [add_zero]
      exact (hB i).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hWt : (W:ℝ)*‖ε‖^2=L⁻¹ := by
    rw [← one_div,eq_div_iff hL.ne']
    convert hε using 1
    ring
  have hS : S-(U:ℂ)=(L⁻¹:ℝ) • ∑ i : J, ((T i)⁻¹-1)*(‖c i‖^2:ℝ) := by
    unfold S U
    rw [Complex.ofReal_div,Complex.ofReal_sum,div_eq_mul_inv,Finset.sum_mul]
    rw [Complex.real_smul,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [norm_mul,mul_pow,Complex.ofReal_mul,div_eq_mul_inv,sub_mul,one_mul,Complex.ofReal_inv]
    have h := congrArg Complex.ofReal hWt
    simp only [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_inv] at h
    rw [← mul_assoc (W:ℂ),h]
    ring
  have hSU : ‖S-(U:ℂ)‖≤χ*b^2 := by
    rw [hS,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
    have hz : (∑ i : J,‖((T i)⁻¹-1)*(‖c i‖^2:ℝ)‖)≤L*(χ*b^2) := by
      refine (Finset.sum_le_sum (g:=fun _ ↦ χ*b^2) (fun i _ ↦ ?_)).trans_eq ?_
      · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul (hy i) (pow_le_pow_left₀ (norm_nonneg _) (hC i) 2) (sq_nonneg _) hχ
      · simp [L,nsmul_eq_mul,Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hz) (inv_nonneg.mpr hL.le)).trans_eq ?_
    rw [← mul_assoc,inv_mul_cancel₀ hL.ne',one_mul]
  have hP := abs_crossoverArcSpatialBlockPinAction_sub_mean_le_of_logIncrements W a ε s hs hε hB hb
  have hPV : ‖(P:ℂ)-(V:ℂ)‖≤(Real.exp δ-Real.exp (-δ))*B^2 := by
    simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hP
  have hOcc := crossoverArcSpatialMeanEnergy_add_indicator A a w
  change U-V=q+G at hOcc
  have hc := congrArg Complex.ofReal hOcc
  simp only [Complex.ofReal_sub,Complex.ofReal_add] at hc
  rw [show S-(P:ℂ)-(G:ℂ)-(q:ℂ)=(S-(U:ℂ))-((P:ℂ)-(V:ℂ)) by linear_combination hc]
  exact (norm_sub_le _ _).trans (add_le_add hSU hPV)

theorem norm_crossoverArcIntegratedOrdinaryRatio_sub_exp_le
    (k : ℕ) (a g : J→ℂ) (w : ℂ) (y : J→ℝ) (v q : ℝ)
    {e r : ℝ} (_he : 0≤e) (he₁ : e≤1)
    (hT : ∀ i,crossoverRankOneAngularFactor (y (Prev i)) (y i)≠0)
    (hR : ∀ i,‖crossoverArcCompanionRadialMoment k 0 a g w y i/
      crossoverArcCompanionOrdinaryApprox k a g w y i-1‖≤r) :
    let S := ∑ i : J,((k+1:ℝ):ℂ)*(‖a i+w*g i‖^2:ℝ)/crossoverRankOneAngularFactor (y (Prev i)) (y i)
    ‖S-(v:ℂ)-(q:ℂ)‖≤e →
    ‖((∏ i,crossoverArcCompanionRadialMoment k 0 a g w y i)/
        crossoverRankOneOrdinaryRadialProduct k 0 y)*Complex.exp (-(v:ℂ))-Complex.exp (q:ℂ)‖≤
      Real.exp q*(2*e+Real.exp e*(Real.exp ((l+1:ℝ)*r)-1)) := by
  intro S hS
  let T (i : J) := crossoverRankOneAngularFactor (y (Prev i)) (y i)
  let C := crossoverRankOneOrdinaryRadialProduct k 0 y
  let M (i : J) := crossoverArcCompanionRadialMoment k 0 a g w y i
  let A (i : J) := crossoverArcCompanionOrdinaryApprox k a g w y i
  let R := ∏ i : J,M i/A i
  let z := S-(v:ℂ)-(q:ℂ)
  have hR' : ‖R-1‖≤Real.exp ((l+1:ℝ)*r)-1 := by
    refine (norm_crossoverComplex_prod_sub_one_le_exp (Finset.univ : Finset J) (fun i ↦ M i/A i)).trans ?_
    apply sub_le_sub_right
    apply Real.exp_le_exp.mpr
    refine (Finset.sum_le_sum (g:=fun _ ↦ r) (fun i _ ↦ hR i)).trans_eq ?_
    simp [nsmul_eq_mul,Nat.cast_succ]
  have hA (i : J) : A i≠0 := by
    unfold A crossoverArcCompanionOrdinaryApprox
    have hW : ((k+1:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (by positivity)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      (pow_ne_zero _ (inv_ne_zero hW))) (pow_ne_zero _ (hT i))) (Complex.exp_ne_zero _)
  have hProd : (∏ i : J,M i)/C=Complex.exp S*R := by
    unfold R
    rw [Finset.prod_div_distrib,show ∏ i : J,A i=C*Complex.exp S from
      crossoverArcCompanionOrdinaryApprox_eq_center_mul_exp k a g w y hT]
    have hC : C≠0 := by
      intro h
      have hz : (∏ i : J,A i)≠0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hA i
      apply hz
      rw [show ∏ i : J,A i=C*Complex.exp S from crossoverArcCompanionOrdinaryApprox_eq_center_mul_exp k a g w y hT,
        h,zero_mul]
    field_simp [Complex.exp_ne_zero,hC]
  have hEq : ((∏ i : J,M i)/C)*Complex.exp (-(v:ℂ))-Complex.exp (q:ℂ)=
      Complex.exp (q:ℂ)*((Complex.exp z-1)+Complex.exp z*(R-1)) := by
    rw [hProd,show (Complex.exp S*R)*Complex.exp (-(v:ℂ))=
      Complex.exp (q:ℂ)*Complex.exp z*R by
        rw [mul_right_comm,← Complex.exp_add,← Complex.exp_add]
        congr 2
        unfold z
        ring]
    ring
  change ‖((∏ i : J,M i)/C)*Complex.exp (-(v:ℂ))-Complex.exp (q:ℂ)‖≤_
  rw [hEq,norm_mul,Complex.norm_exp,Complex.ofReal_re]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (Complex.norm_exp_sub_one_le (hS.trans he₁)).trans
      (mul_le_mul_of_nonneg_left hS (by norm_num))
  · rw [norm_mul,Complex.norm_exp]
    exact mul_le_mul (Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hS)) hR'
      (norm_nonneg _) (Real.exp_nonneg _)

end NHBandPoisson
