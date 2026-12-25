module

public import NHBandPoisson.CrossoverRankOneMixedFlatGrade
public import NHBandPoisson.CrossoverDefectRowRadius
public import NHBandPoisson.CrossoverDefectRowInterpolation

/-! The scalar staircase grade bound survives damaged base rows.
Each damaged row contributes its own radius penalty. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

set_option maxHeartbeats 2400000 in
theorem exists_norm_coeff_crossoverRankOneFlatSourcePolynomial_defects_le
    {C : ℝ} (hC : 0<C) :
    ∃ A>0, ∀ (l p : ℕ) (x : Fin l→ℝ) (y : Fin (l+1)→ℝ) (t d₀ : ℂ)
      (D E : Matrix (Fin (l+1)⊕Fin (l+1)) (Fin (l+1)⊕Fin (l+1)) ℂ)
      (S : Finset (Fin (l+1)⊕Fin (l+1))), IsUnit D.det →
      (∀ i, (∑ j,‖D⁻¹ i j‖)≤C) → (∀ j, (∑ i,‖D⁻¹ i j‖)≤C) →
      (∀ i∉S,∀ j,E i j=0) → ∀ Γ : ℝ, ‖D.det/d₀‖≤Real.exp Γ →
      ‖(crossoverRankOneFlatSourcePolynomial x y t d₀ (D+E)).coeff p‖≤
        (A*2^S.card*Real.exp (Γ+3*ginibreScalarDiagonalIntervalSupport 1 x+
          ginibreScalarDiagonalIntervalSupport p x)*
          (((8*C)*((l+1:ℕ):ℝ)*‖t‖)^p/(p.factorial:ℝ)))*
          (∏ i∈S, (1+(crossoverDefectRowRadius C S E i)⁻¹)) := by
  obtain ⟨A,hA,H⟩ := norm_coeff_crossoverRankOneFlatSourcePolynomial_le
    (K:=2*C) (C:=2*C) (by positivity) (by positivity)
  refine ⟨A,hA,?_⟩
  intro l p x y t d₀ D E S hD hRow hCol hE Γ hRatio
  let I := Fin (l+1)⊕Fin (l+1)
  let r := crossoverDefectRowRadius C S E
  let D₁ (w : I→ℂ) := D+Matrix.diagonal w*E
  let f (w : I→ℂ) := (crossoverRankOneFlatSourcePolynomial x y t d₀ (D₁ w)).coeff p
  let F := (A*2^S.card*Real.exp (Γ+3*ginibreScalarDiagonalIntervalSupport 1 x+
    ginibreScalarDiagonalIntervalSupport p x)*
      (((8*C)*((l+1:ℕ):ℝ)*‖t‖)^p/(p.factorial:ℝ)))
  have hAff (i : I) (v : I→ℂ) : ∃ a b : ℂ, ∀ z, f (Function.update v i z)=a+z*b := by
    unfold f crossoverRankOneFlatSourcePolynomial crossoverRankOneCanonicalSourcePolynomial
    dsimp only
    let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ j,x j)
    let M := crossoverRankOnePhysicalMass b
    let u := crossoverRankOneAngularScalar y
    let s := crossoverRankOnePositiveNormal M
    let q := crossoverRankOneReciprocalNormal M
    let V := crossoverPairedNormalColumns (fun j ↦ (s j:ℂ)) (fun j ↦ u j*q j)
    let U := crossoverPairedNormalColumns (fun j ↦ u j*s j) (fun j ↦ (q j:ℂ))
    let c := (crossoverRankOnePhysicalReciprocalJacobian b:ℂ)/d₀
    obtain ⟨a,a',ha⟩ := crossoverBorderedSourcePolynomial_coeff_affine_row D E
      (crossoverRankOneGaugedCutStaircase x y t) V Uᴴ p i v
    refine ⟨c*a,c*a',fun z ↦ ?_⟩
    change (Polynomial.C c*crossoverBorderedSourcePolynomial (D₁ (Function.update v i z))
      (crossoverRankOneGaugedCutStaircase x y t) V Uᴴ).coeff p=c*a+z*(c*a')
    rw [Polynomial.coeff_C_mul,show D₁ (Function.update v i z)=
      D+Matrix.diagonal (Function.update v i z)*E from rfl,ha z]
    ring
  have hCircle (w : I→ℂ) (hw : ∀ i∈S, ‖w i‖=r i) : ‖f w‖≤F := by
    obtain ⟨hDW,hInv,hRW,hCW,hDet⟩ :=
      crossoverDefectRowPerturbation_sums_le D E S hD hC hRow hCol hE w hw
    let G := Γ+(S.card:ℝ)*Real.log 2
    have hExpo : Real.exp ((S.card:ℝ)*Real.log 2)=2^S.card := by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
    have hRatioW : ‖(D₁ w).det/d₀‖≤Real.exp G := by
      unfold G
      rw [norm_div,Real.exp_add,hExpo]
      refine ((div_le_div_of_nonneg_right hDet (norm_nonneg d₀)).trans_eq
        (mul_div_assoc _ _ _)).trans ?_
      rw [← norm_div,mul_comm (Real.exp Γ)]
      exact mul_le_mul_of_nonneg_left hRatio (by positivity)
    have h := H l p x y t d₀ (D₁ w) hDW hInv hRW hCW G hRatioW
    refine h.trans_eq ?_
    unfold G F
    rw [show 4*(2*C)=8*C by ring,
      show Γ+(S.card:ℝ)*Real.log 2+3*ginibreScalarDiagonalIntervalSupport 1 x+
          ginibreScalarDiagonalIntervalSupport p x=
        ((S.card:ℝ)*Real.log 2)+(Γ+3*ginibreScalarDiagonalIntervalSupport 1 x+
          ginibreScalarDiagonalIntervalSupport p x) by ring,
      Real.exp_add,hExpo]
    ring
  let v : I→ℂ := fun _ ↦ 1
  have h := norm_separately_affine_le_prod f hAff S r
    (crossoverDefectRowRadius_pos hC S E) v (fun _ _ ↦ rfl)
    (fun w hw _ ↦ hCircle w hw)
  have hD₁ : D₁ v=D+E := by
    have hId : Matrix.diagonal v=1 := by
      ext i j
      by_cases h : i=j <;> simp [v,Matrix.one_apply,h]
    unfold D₁
    rw [hId,Matrix.one_mul]
  change ‖(crossoverRankOneFlatSourcePolynomial x y t d₀ (D₁ v)).coeff p‖≤_ at h
  rwa [hD₁] at h

theorem exists_norm_eval_crossoverRankOneFlatSourcePolynomial_defects_le
    {C : ℝ} (hC : 0<C) :
    ∃ A>0, ∀ (l : ℕ) (x : Fin l→ℝ) (y : Fin (l+1)→ℝ) (t d₀ : ℂ)
      (D E : Matrix (Fin (l+1)⊕Fin (l+1)) (Fin (l+1)⊕Fin (l+1)) ℂ)
      (S : Finset (Fin (l+1)⊕Fin (l+1))), IsUnit D.det →
      (∀ i, (∑ j,‖D⁻¹ i j‖)≤C) → (∀ j, (∑ i,‖D⁻¹ i j‖)≤C) →
      (∀ i∉S,∀ j,E i j=0) → ∀ Γ : ℝ, ‖D.det/d₀‖≤Real.exp Γ →
      let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ i,x i)
      ‖(crossoverRankOneFlatSourcePolynomial x y t d₀ (D+E)).eval 1‖≤
        (A*2^S.card*Real.exp (Γ+4*(∑ i,|b i|)+(8*C)*((l+1:ℕ):ℝ)*‖t‖))*
          (∏ i∈S, (1+(crossoverDefectRowRadius C S E i)⁻¹)) := by
  obtain ⟨A,hA,H⟩ := exists_norm_coeff_crossoverRankOneFlatSourcePolynomial_defects_le hC
  refine ⟨A,hA,?_⟩
  intro l x y t d₀ D E S hD hRow hCol hE Γ hRatio b
  let P := crossoverRankOneFlatSourcePolynomial x y t d₀ (D+E)
  let M := ∑ i, |b i|
  let T := (8*C)*((l+1:ℕ):ℝ)*‖t‖
  let R := ∏ i∈S, (1+(crossoverDefectRowRadius C S E i)⁻¹)
  let B := A*2^S.card*Real.exp (Γ+4*M)*R
  have hR : 0≤R := Finset.prod_nonneg fun i _ ↦
    add_nonneg zero_le_one (inv_nonneg.mpr (crossoverDefectRowRadius_pos hC S E i).le)
  have hT : 0≤T := by unfold T; positivity
  have hB : 0≤B := by unfold B; positivity
  have hCoeff (p : ℕ) : ‖P.coeff p‖≤B*(T^p/(p.factorial:ℝ)) := by
    refine (H l p x y t d₀ D E S hD hRow hCol hE Γ hRatio).trans ?_
    have h1 : ginibreScalarDiagonalIntervalSupport 1 x≤M :=
      ginibreScalarDiagonalIntervalSupport_le_sum_abs 1 x
    have h2 : ginibreScalarDiagonalIntervalSupport p x≤M :=
      ginibreScalarDiagonalIntervalSupport_le_sum_abs p x
    have hExp : Real.exp (Γ+3*ginibreScalarDiagonalIntervalSupport 1 x+
        ginibreScalarDiagonalIntervalSupport p x)≤Real.exp (Γ+4*M) :=
      Real.exp_le_exp.mpr (by linarith only [h1,h2])
    calc
      _ ≤ A*2^S.card*Real.exp (Γ+4*M)*(T^p/(p.factorial:ℝ))*R := by gcongr
      _ = _ := by unfold B; ring
  refine (norm_polynomial_eval_one_le_exp P
    (natDegree_crossoverRankOneFlatSourcePolynomial_le x y t d₀ (D+E)) hB hT
    (fun p _ ↦ hCoeff p)).trans_eq ?_
  change (A*2^S.card*Real.exp (Γ+4*M)*R)*Real.exp T=
    (A*2^S.card*Real.exp (Γ+4*M+T))*R
  rw [Real.exp_add (Γ+4*M) T]
  ring

end NHBandPoisson
