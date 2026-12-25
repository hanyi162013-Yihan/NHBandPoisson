module

public import NHBandPoisson.GinibreRadialPolynomialIntegral
public import NHBandPoisson.GinibreSpecialRadialCoefficientBound

/-! Conditional on the angular variables, the special determinant admits a simultaneous radial replacement. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal BigOperators ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ

theorem exists_norm_ginibreSpecialRadialReplacement_le_exp
    (hk : 0 < k) {qMax : ℝ} (hqMax₀ : 0 ≤ qMax) (hqMax : qMax < 1) :
    ∃ b > 0, ∃ σ > 0, ∃ C > 0, ∃ R ≥ 1,
      ∀ (L m : ℕ), 0 < L → m ≤ L*k →
      ∀ (n : ℕ), 4*(k*k) ≤ k+n →
      ∀ (q : ℝ), 0 ≤ q → q ≤ qMax → ∀ Ξ : Fin L → M, (∀ i, ‖Ξ i-q • (1:M)‖ ≤ b) →
      ∀ (D : Matrix (Fin m) (Fin m) ℂ) (z : F → ℂ)
        (P : Fin L → Matrix (Fin m) F ℂ) (Q : Fin L → Matrix F (Fin m) ℂ)
        (B : Fin L → Matrix (Fin m) (Fin m) ℂ) (Y y : Fin L → M) (α : ℝ),
      0 ≤ α → (Dᴴ*D).trace.re ≤ α → (∀ a, ‖z a‖ ≤ 1) →
      (∀ i, (B i).PosSemidef) → ((1:Matrix (Fin m) (Fin m) ℂ)-∑ i, B i).PosSemidef →
      (∀ i a b, ‖Y i a b‖ ≤ 1) → (∀ i a b, ‖y i a b‖ ≤ 1) →
      (∑ i : Fin L, ∑ a : F, ∑ p : Fin m, ‖P i p a‖^2) ≤ (m:ℝ) →
      (∑ i : Fin L, ∑ a : F, ∑ p : Fin m, ‖Q i a p‖^2) ≤ (m:ℝ) →
      let w : ℝ := ((k+n:ℕ):ℝ)
      let Bsp (X : Fin L → M) := (ginibreFormalSpecialMatrix (RingHom.id ℂ) D z
        (fun i ↦ P i*Q i) B (fun i ↦ X i*Y i) y).det
      ‖ginibreRadialFieldNormalization w n Ξ *
          (∫ X : Fin L → M, Bsp X*(∏ i, ((X i+Ξ i).det)^n)
            ∂Measure.pi (fun _ : Fin L ↦ ginibreScaledWishartLaw w k k)) -
        (∫ X : Fin L → M, Bsp (fun i ↦ X i-Ξ i)
          ∂Measure.pi (fun _ : Fin L ↦ ginibreScaledWishartLaw w (k+n) k))‖ ≤
        C*(L:ℝ)*R^L*Real.exp (4*(k:ℝ)*α-σ*w) := by
  obtain ⟨b,hb,σ,hσ,C,hC,K,hK,h⟩ :=
    exists_norm_ginibreRadialPolynomialIntegralReplacement_le_exp.{0,0} hk (k*k) hqMax₀ hqMax
  let A := (4+(k:ℝ))
  let S := ((k*k+1:ℕ):ℝ)
  let R := S^(k*k)*A^(3*(k*k))*K
  have hA : 1 ≤ A := by dsimp [A]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hS : 1 ≤ S := by unfold S; exact_mod_cast (show 1 ≤ k*k+1 by omega)
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hS) (one_le_pow₀ hA)) hK
  refine ⟨b,hb,σ,hσ,C,hC,R,hR,?_⟩
  intro L m hL hm n hn q hq hq' Ξ hΞ D z P Q B Y y α hα hD hz hB hSum hY hy hP hQ w Bsp
  let T := Fin L × (F × F) → Option (F × F)
  let c (θ : T) := (ginibreSpecialRadialChoicesMatrix D z P Q B Y y θ).det
  let a (θ : T) (i : Fin L) := ginibreSpecialRadialMonomialSlots θ i
  have hPoly (X : Fin L → M) : Bsp X = ∑ θ : T, c θ * ∏ i, ginibreRadialMonomial (a θ i) (X i) :=
    det_ginibreFormalSpecialMatrix_radial_monomials D z P Q B X Y y
  have hDim : Fintype.card (GinibreDualityFlavorIndex m k ⊕ (Fin L × (F × F))) ≤ 3*(k*k)*L := by
    have hCard : Fintype.card (GinibreDualityFlavorIndex m k ⊕ (Fin L × (F × F))) =
        2*(m*k)+L*(k*k) := by simp [GinibreDualityFlavorIndex,GinibreFlavorIndex,two_mul]
    rw [hCard]
    calc
      _ ≤ 2*((L*k)*k)+L*(k*k) := by gcongr
      _ = _ := by ring
  have hCoeff (θ : T) : ‖c θ‖ ≤ A^(3*(k*k)*L)*Real.exp (4*(k:ℝ)*α) := by
    let G := GinibreDualityFlavorIndex m k ⊕ (Fin L × (F × F))
    have hf : ‖c θ‖^2 ≤ A^(Fintype.card G)*Real.exp (4*(k:ℝ)*α) :=
      norm_det_sq_ginibreSpecialRadialChoicesMatrix_le hk hL D z P Q B Y y θ
        hα hD hz hB hSum hY hy hP hQ
    have hf' := hf.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA hDim)
      (Real.exp_nonneg _))
    by_cases hθ : ‖c θ‖ ≤ 1
    · exact hθ.trans (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA)
        (Real.one_le_exp (by positivity)))
    · exact (le_self_pow₀ (le_of_lt (lt_of_not_ge hθ)) (by decide : (2:ℕ)≠0)).trans hf'
  have hCoeffSum : (∑ θ : T, ‖c θ‖) ≤ S^(L*(k*k))*(A^(3*(k*k)*L)*Real.exp (4*(k:ℝ)*α)) := by
    calc
      _ ≤ ∑ _θ : T, A^(3*(k*k)*L)*Real.exp (4*(k:ℝ)*α) := Finset.sum_le_sum (fun θ _ ↦ hCoeff θ)
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,T,card_ginibreSpecialRadialChoices,
          Nat.cast_pow,S]
  have hRep := h n hn q hq hq' Ξ hΞ a c
  simp only [Fintype.card_fin] at hRep
  simp_rw [hPoly]
  refine hRep.trans ?_
  calc
    _ ≤ S^(L*(k*k))*(A^(3*(k*k)*L)*Real.exp (4*(k:ℝ)*α)) *
        (L:ℝ)*K^L*(C*Real.exp (-σ*w)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCoeffSum (by positivity)) (by positivity)) (by positivity)
    _ = _ := by
      unfold R
      rw [sub_eq_add_neg, Real.exp_add, mul_pow, mul_pow,← pow_mul,← pow_mul,Nat.mul_comm L]
      ring

end NHBandPoisson
