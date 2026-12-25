module

public import NHBandPoisson.CrossoverResidualScaledState

/-! The diagonal defect scaling is compatible with an arbitrarily
small Gaussian reserve for the strict source. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

set_option maxHeartbeats 2500000 in
theorem exists_norm_det_ginibreResidualCompression_le_scaled_linear_reserve
    (f : ℕ) {C T B θ : ℝ} (hB : 0≤B) (hθ : 0<θ) :
    ∃ K : ℝ, 0≤K ∧ ∀ {I F J : Type*} [Fintype I] [DecidableEq I]
      [Fintype F] [DecidableEq F] [Fintype J] [DecidableEq J], Fintype.card F=f →
      ∀ (A : Matrix (I⊕I) (I⊕I) ℂ) (E L R Q S : Matrix I I ℂ)
        (U : ComplexUnitary (I⊕I)) (e : F⊕J≃I⊕I)
        (j : ℕ) (u : I → ℝ) (_hu : ∀ i, 0 < u i ∧ u i ≤ 1) {κ : ℝ}, 0≤κ →
        let D := Matrix.diagonal (fun i => (u i:ℂ))
        let n := (Finset.univ.filter (fun i => u i ≠ 1)).card
        IsUnit A.det → ‖A⁻¹‖≤C → (1-Q).det=1 → (∀ i, Q i i=0) → (1-Q)*S=R →
        ‖(A⁻¹*ginibreResidualOffDiagonal E).trace‖≤T*κ →
        ginibreComplexFrobeniusSq E≤θ/(4*(1+C^2))*κ^2 →
        ginibreComplexFrobeniusSq L≤B*κ^2 → ginibreComplexFrobeniusSq (D*R)≤B →
        ginibreComplexFrobeniusSq (D*Q)≤B*j →
        ∀ ω : ℂ, (∏ i, u i)^2 * ‖((U.valᴴ*(A+ω • ginibreResidualOffDiagonal (E+L*S))*U.val).submatrix
          (e ∘ Sum.inr) (e ∘ Sum.inr)).det‖≤‖A.det‖*Real.exp (K*(1+(j:ℝ))+θ*(‖ω‖*κ)^2+n) := by
  let d := 1+C^2
  let m := θ/(2*d*(1+B))
  let ρ := Real.sqrt m
  let K := (2+C^2)*(f:ℝ)/2+d*(ρ⁻¹)^2*B/2+T^2/(2*θ)+B
  have hd : 0<d := by dsimp only [d]; positivity
  have hm : 0<m := by dsimp only [m]; positivity
  have hρ : 0<ρ := Real.sqrt_pos.2 hm
  have hρ₂ : ρ^2=m := Real.sq_sqrt hm.le
  have hK : 0≤K := by dsimp only [K]; positivity
  refine ⟨K,hK,?_⟩
  intro I F J _ _ _ _ _ _ hF A E L R Q S U e j u hu κ hκ D n hA hAInv hQ hQtr hQS hTr hE hL hR hQHS ω
  let L' := (ρ:ℂ) • L
  let R' := ((ρ⁻¹:ℝ):ℂ) • R
  let S' := ((ρ⁻¹:ℝ):ℂ) • S
  have hQS' : (1-Q)*S'=R' := by simp only [S',R',Matrix.mul_smul,hQS]
  have hEq : L'*S'=L*S := by
    have hh : (ρ:ℂ)*((ρ⁻¹:ℝ):ℂ)=1 := by
      rw [← Complex.ofReal_mul,mul_inv_cancel₀ hρ.ne',Complex.ofReal_one]
    simp only [L',S',Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm ((ρ⁻¹:ℝ):ℂ) (ρ:ℂ),hh,one_smul]
  have hL' : ginibreComplexFrobeniusSq L'≤m*B*κ^2 := by
    change ginibreRectangularEnergy L'≤_
    rw [show L'=(ρ:ℂ) • L from rfl,ginibreRectangularEnergy_smul,
      Complex.norm_real,Real.norm_of_nonneg hρ.le,hρ₂,mul_assoc]
    exact mul_le_mul_of_nonneg_left hL hm.le
  have hρ' : 0≤ρ⁻¹ := inv_nonneg.mpr hρ.le
  have hR' : ginibreComplexFrobeniusSq (D*R')≤(ρ⁻¹)^2*B := by
    change ginibreRectangularEnergy (D*R')≤_
    rw [show R'=((ρ⁻¹:ℝ):ℂ) • R from rfl,Matrix.mul_smul,ginibreRectangularEnergy_smul,
      Complex.norm_real,Real.norm_of_nonneg hρ']
    exact mul_le_mul_of_nonneg_left hR (sq_nonneg _)
  have hA₂ : ‖A⁻¹‖^2≤C^2 := pow_le_pow_left₀ (norm_nonneg _) hAInv 2
  have hMain : ‖A⁻¹‖^2*ginibreComplexFrobeniusSq E≤(θ/4)*κ^2 := by
    calc
      _ ≤ C^2*(θ/(4*(1+C^2))*κ^2) :=
        mul_le_mul hA₂ hE (ginibreComplexFrobeniusSq_nonneg _) (sq_nonneg C)
      _ ≤ _ := by
        have hc : C^2*(θ/(4*(1+C^2)))≤θ/4 := by
          rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0<4*(1+C^2))]
          linarith
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have hmB : d*(m*B)/2≤θ/4 := by
    have hh : m*(2*d*(1+B))=θ :=
      div_mul_cancel₀ _ (by positivity)
    nlinarith only [hh,mul_nonneg hd.le hm.le]
  let y := ‖ω‖*κ
  have hLinear : T*y≤T^2/(2*θ)+(θ/2)*y^2 := by
    have hh := sq_nonneg (θ*y-T)
    apply le_of_sub_nonpos
    rw [sub_add_eq_sub_sub,sub_right_comm]
    apply sub_nonpos.mpr
    apply (le_div_iff₀ (show 0<2*θ by positivity)).mpr
    nlinarith only [hh]
  have hBase : (2+‖A⁻¹‖^2)*(Fintype.card F:ℝ)/2≤(2+C^2)*(f:ℝ)/2 := by
    rw [hF]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl hA₂) (Nat.cast_nonneg _)) zero_le_two
  have hOut : (1+‖A⁻¹‖^2)*(‖ω‖^2*ginibreComplexFrobeniusSq L'+ginibreComplexFrobeniusSq (D*R'))/2 ≤
      (θ/4)*y^2+d*(ρ⁻¹)^2*B/2 := by
    calc
      _ ≤ d*(‖ω‖^2*(m*B*κ^2)+(ρ⁻¹)^2*B)/2 := by
        apply div_le_div_of_nonneg_right _ zero_le_two
        exact mul_le_mul (add_le_add le_rfl hA₂) (add_le_add
          (mul_le_mul_of_nonneg_left hL' (sq_nonneg _)) hR')
            (add_nonneg (mul_nonneg (sq_nonneg _) (ginibreComplexFrobeniusSq_nonneg _))
              (ginibreComplexFrobeniusSq_nonneg (D*R'))) hd.le
      _ = (d*(m*B)/2)*y^2+d*(ρ⁻¹)^2*B/2 := by dsimp only [y]; ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hmB (sq_nonneg _)) le_rfl
  have hTr' : ‖ω‖*‖(A⁻¹*ginibreResidualOffDiagonal E).trace‖≤T*y := by
    refine (mul_le_mul_of_nonneg_left hTr (norm_nonneg _)).trans_eq ?_
    dsimp only [y]
    ring
  have hE' : ‖ω‖^2*‖A⁻¹‖^2*ginibreComplexFrobeniusSq E≤(θ/4)*y^2 := by
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hMain (sq_nonneg _)).trans_eq ?_
    dsimp only [y]
    ring
  have hConst : (2+C^2)*(f:ℝ)/2+d*(ρ⁻¹)^2*B/2+T^2/(2*θ)+B*j≤K*(1+(j:ℝ)) := by
    let K₀ := (2+C^2)*(f:ℝ)/2+d*(ρ⁻¹)^2*B/2+T^2/(2*θ)
    have hK₀ : 0≤K₀ := by dsimp only [K₀]; positivity
    change K₀+B*j≤K*(1+(j:ℝ))
    calc
      _ ≤ K+K*j :=
        add_le_add (show K₀≤K from le_add_of_nonneg_right hB)
          (mul_le_mul_of_nonneg_right (show B≤K from le_add_of_nonneg_left hK₀) (Nat.cast_nonneg _))
      _ = _ := by ring
  have h := norm_det_ginibreResidualCompression_le_scaled_state_feedback A E L' R' Q S' U e ω hA hQ hQtr hQS' u hu
  dsimp only at h
  rw [hEq] at h
  apply h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
  change _≤K*(1+(j:ℝ))+θ*y^2+n
  linarith only [hTr',hLinear,hBase,hE',hOut,hQHS,hConst]

end NHBandPoisson
