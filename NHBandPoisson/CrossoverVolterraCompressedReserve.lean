module

public import NHBandPoisson.CrossoverRefinedVolterraCompression

/-! A compressed transfer determinant has an arbitrarily small
quadratic growth coefficient if the trace of its within-interval
part has the localized resolvent bound. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

private theorem frobenius_sq_of_volterra_off_diagonal {I : Type*} [Fintype I]
    (E : Matrix I I ℂ) :
    ginibreComplexFrobeniusSq (Matrix.fromBlocks (0 : Matrix I I ℂ) E (-Eᴴ) (0 : Matrix I I ℂ)) =
      2*ginibreComplexFrobeniusSq E := by
  simp only [ginibreComplexFrobeniusSq,Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply,Matrix.neg_apply,Matrix.conjTranspose_apply,norm_neg,norm_star,
    norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),Finset.sum_const_zero,zero_add,add_zero]
  rw [Finset.sum_comm (f:=fun (j i : I) ↦ ‖E j i‖^2),two_mul]

theorem exists_norm_det_ginibreVolterraCompression_le_reserve
    (f s v : ℕ) {C S B a θ : ℝ} (hC : 0≤C) (hS : 0≤S) (hB : 0≤B) (ha : 1≤a) (hθ : 0<θ) :
    ∃ b : ℕ, 0<b ∧ ∃ K : ℝ, 0≤K ∧ ∀ {L : ℕ}, b≤L →
      ∀ {F J G P : Type*} [Fintype F] [DecidableEq F] [Fintype J] [DecidableEq J]
        [Fintype G] [DecidableEq G] [Nonempty G] [Fintype P] [DecidableEq P],
      Fintype.card F=v → Fintype.card G=f →
      ∀ (H : Fin L → Matrix F F ℂ) (label : Fin L→J) (start : J→ℕ)
        (D : Matrix (Fin L×F) (Fin L×F) ℂ),
      (∀ i, start (label i) ≤ i.val) →
      (∀ i, ((Finset.univ : Finset (Fin L×F)).filter (fun j ↦ D i j≠0)).card≤s) →
      let j := Fintype.card J
      let A := a^j
      let R := ginibreCutVolterraMatrix H
      let V₀ := ginibreResetVolterraMatrix H label start
      B≤A → (∀ i j, ‖V₀ i j‖≤B) → (∀ i j, ‖(R-V₀) i j‖≤A) →
      let κ := Real.sqrt ((L:ℝ)*ginibreComplexFrobeniusSq D)
      let off (E : Matrix (Fin L×F) (Fin L×F) ℂ) :=
        Matrix.fromBlocks (0 : Matrix (Fin L×F) (Fin L×F) ℂ) E (-Eᴴ) 0
      ∀ (T : Matrix ((Fin L×F)⊕(Fin L×F)) ((Fin L×F)⊕(Fin L×F)) ℂ)
        (U : ComplexUnitary ((Fin L×F)⊕(Fin L×F))) (e : G⊕P≃(Fin L×F)⊕(Fin L×F)),
      IsUnit T.det → ‖T⁻¹‖≤C →
      (∀ V : Matrix (Fin L×F) (Fin L×F) ℂ, (∀ i j, ‖V i j‖≤B) → ‖(T⁻¹*off (D*V)).trace‖≤S*κ) →
      ∀ ω : ℂ, ‖((U.valᴴ*(T+ω • off (D*R))*U.val).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det‖ ≤
        ‖T.det‖*Real.exp (K*(1+(j:ℝ)^2)+θ*(‖ω‖*κ)^2) := by
  let d := (s:ℝ)*(v:ℝ)
  let c := (1+C)*(1+Real.sqrt (2*d))
  have hd : 0≤d := by dsimp only [d]; positivity
  have hc : 1≤c := by
    have hh := mul_le_mul (show (1:ℝ)≤1+C by linarith)
      (le_add_of_nonneg_right (Real.sqrt_nonneg (2*d))) zero_le_one (by positivity : 0≤1+C)
    simpa only [c,one_mul] using hh
  obtain ⟨b,hb⟩ := exists_nat_gt (16*C^2*d*B^2/θ)
  have hb' : 0<(b:ℝ) := (by positivity : 0≤16*C^2*d*B^2/θ).trans_lt hb
  have hb₀ : 0<b := by exact_mod_cast hb'
  let r₀ := 2*b*v
  let h₀ := 7+Real.log c
  let h₁ := Real.log a
  let K := 2*(2+C^2)*(f:ℝ)+(r₀:ℝ)*(h₀+h₁)+(S^2+(r₀:ℝ)^2)/θ
  have h₀₀ : 0≤h₀ := add_nonneg (by norm_num) (Real.log_nonneg hc)
  have h₁₀ : 0≤h₁ := Real.log_nonneg ha
  have hK : 0≤K := by dsimp only [K]; positivity
  refine ⟨b,hb₀,K,hK,?_⟩
  intro L hbL F J G P _ _ _ _ _ _ _ _ _ hF hG H label start D hStart hSupp j A R V₀ hBA hOld hOut
    κ off T U e hT hInv hTrace ω
  obtain ⟨V,hV₀,hVR,hR,hRank⟩ :=
    exists_ginibreResetVolterra_refinement_fraction H label start hStart hb₀ hbL hB hBA hOld hOut
  let E₀ := off (D*V)
  let Δ := off (D*(R-V))
  let H₁ := (4/b)*d*B^2
  let B₁ := (1+Real.sqrt (2*d))*A
  have hκ : 0≤κ := Real.sqrt_nonneg _
  have hκ₂ : κ^2=(L:ℝ)*ginibreComplexFrobeniusSq D := by
    dsimp only [κ]
    exact Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (ginibreComplexFrobeniusSq_nonneg _))
  have hA₁ : 1≤A := one_le_pow₀ ha
  have hB₁ : 1≤B₁ := by
    have hh := mul_le_mul (le_add_of_nonneg_right (Real.sqrt_nonneg (2*d))) hA₁ zero_le_one
      (by positivity : 0≤1+Real.sqrt (2*d))
    simpa only [B₁,one_mul] using hh
  have he : E₀+Δ=off (D*R) := by
    have h : D*V+D*(R-V)=D*R := by rw [← Matrix.mul_add,show V+(R-V)=R by abel]
    rw [← h]
    dsimp only [E₀,Δ,off]
    rw [Matrix.fromBlocks_add]
    simp only [zero_add,Matrix.conjTranspose_add,neg_add]
  have hHS : ginibreComplexFrobeniusSq E₀ ≤ H₁*κ^2 := by
    rw [frobenius_sq_of_volterra_off_diagonal,hκ₂]
    apply (mul_le_mul_of_nonneg_left (ginibreComplexFrobeniusSq_sparse_mul_le_of_row_energy D V s hSupp hVR)
      (by norm_num)).trans_eq
    rw [hF]
    dsimp only [H₁,d]
    ring
  have hReset : ginibreComplexFrobeniusSq Δ≤(B₁*κ)^2 := by
    rw [frobenius_sq_of_volterra_off_diagonal]
    have hrow (i : Fin L×F) : ∑ j, ‖(R-V) i j‖^2≤((L:ℝ)*(v:ℝ))*A^2 := by
      calc
        _ ≤ ∑ _j : Fin L×F, A^2 :=
          Finset.sum_le_sum (fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hR i j) 2)
        _ = _ := by simp [Fintype.card_prod,Fintype.card_fin,hF,nsmul_eq_mul,Nat.cast_mul]
    apply (mul_le_mul_of_nonneg_left (ginibreComplexFrobeniusSq_sparse_mul_le_of_row_energy D (R-V) s hSupp hrow)
      (by norm_num)).trans
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg (2*d))
      (show Real.sqrt (2*d)≤1+Real.sqrt (2*d) from le_add_of_nonneg_left zero_le_one) 2
    rw [Real.sq_sqrt (by positivity)] at hs
    rw [mul_pow,hκ₂]
    dsimp only [B₁]
    rw [mul_pow]
    have h := mul_le_mul_of_nonneg_right hs (show 0≤A^2*((L:ℝ)*ginibreComplexFrobeniusSq D) from
      mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (ginibreComplexFrobeniusSq_nonneg _)))
    dsimp only [d] at h
    nlinarith only [h]
  have hR₀ : Δ.rank≤r₀*j := by
    apply (hRank D).trans_eq
    rw [hF]
    dsimp only [j,r₀]
    ring
  have hi := norm_det_ginibreCompression_le_gaussian_reserve T E₀ Δ U e ω hT (r₀*j)
    hC hS (by dsimp only [H₁]; positivity) hB₁ hκ (half_pos hθ) hInv (hTrace V hV₀) hHS hR₀ hReset
  rw [he] at hi
  apply hi.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
  have hLog : Real.log ((1+C)*B₁)=Real.log c+(j:ℝ)*h₁ := by
    dsimp only [B₁,A,c,h₁]
    rw [← mul_assoc,Real.log_mul (by positivity) (by positivity),Real.log_pow]
  have hquad : 2*C^2*H₁+θ/2≤θ := by
    have h := (div_lt_iff₀ hθ).mp hb
    have hh : 16*C^2*d*B^2/(b:ℝ)≤θ := (div_le_iff₀ hb').mpr (by linarith only [h])
    calc
      _ = (16*C^2*d*B^2/(b:ℝ))/2+θ/2 := by dsimp only [H₁]; ring
      _ ≤ _ := by linarith only [hh]
  have hJ : (j:ℝ)≤1+(j:ℝ)^2 := by nlinarith only [sq_nonneg ((j:ℝ)-1)]
  have hFixed : 2*(2+C^2)*(f:ℝ)≤2*(2+C^2)*(f:ℝ)*(1+(j:ℝ)^2) :=
    le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
  have hRj : ((r₀:ℝ)*(j:ℝ))*(h₀+(j:ℝ)*h₁)≤(r₀:ℝ)*(h₀+h₁)*(1+(j:ℝ)^2) := by
    calc
      _ = (r₀:ℝ)*(h₀*j+(j:ℝ)^2*h₁) := by ring
      _ ≤ (r₀:ℝ)*(h₀*(1+(j:ℝ)^2)+(1+(j:ℝ)^2)*h₁) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact add_le_add (mul_le_mul_of_nonneg_left hJ h₀₀)
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) h₁₀)
      _ = _ := by ring
  have hSq : (S+(r₀:ℝ)*(j:ℝ))^2/(4*(θ/2)) ≤ ((S^2+(r₀:ℝ)^2)/θ)*(1+(j:ℝ)^2) := by
    rw [show 4*(θ/2)=2*θ by ring,← div_div,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hθ]
    nlinarith only [sq_nonneg (S-(r₀:ℝ)*(j:ℝ)),sq_nonneg (r₀:ℝ),
      mul_nonneg (sq_nonneg S) (sq_nonneg (j:ℝ))]
  have hY := mul_le_mul_of_nonneg_right hquad (sq_nonneg (‖ω‖*κ))
  rw [hG,hLog,Nat.cast_mul]
  dsimp only [K,h₀,h₁] at hRj ⊢
  nlinarith only [hSq,hRj,hFixed,hY]

end NHBandPoisson
