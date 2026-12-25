module

public import NHBandPoisson.GinibreUnitaryRegularHaar
public import NHBandPoisson.GinibreWeylGaussianIntegral
public import Mathlib.Order.Interval.Finset.Fin

/-! The scalar Cayley map sends the real Vandermonde to the circular
Vandermonde, with one denominator factor per incident pair. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

theorem ginibreScalarCayley_norm_denominator_sq (a : ℝ) :
    ‖1-Complex.I*(a:ℂ)‖^2=1+a^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  simp [Complex.mul_re,Complex.mul_im,pow_two]

private theorem ginibreScalarCayley_denominator_ne_zero' (a : ℝ) :
    1-Complex.I*(a:ℂ)≠0 := by
  intro h
  have he := ginibreScalarCayley_norm_denominator_sq a
  rw [h,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] at he
  linarith only [he,sq_nonneg a]

theorem ginibreScalarCayley_sub (a b : ℝ) :
    ginibreScalarCayley b-ginibreScalarCayley a =
      (2*Complex.I*((b:ℂ)-(a:ℂ)))/((1-Complex.I*(a:ℂ))*(1-Complex.I*(b:ℂ))) := by
  unfold ginibreScalarCayley
  field_simp [ginibreScalarCayley_denominator_ne_zero' a,ginibreScalarCayley_denominator_ne_zero' b]
  ring

theorem norm_sq_ginibreScalarCayley_sub (a b : ℝ) :
    ‖ginibreScalarCayley b-ginibreScalarCayley a‖^2 = 4*(b-a)^2/((1+a^2)*(1+b^2)) := by
  rw [ginibreScalarCayley_sub,norm_div,div_pow,norm_mul (1-Complex.I*(a:ℂ)),
    mul_pow,ginibreScalarCayley_norm_denominator_sq,ginibreScalarCayley_norm_denominator_sq]
  congr 1
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs,show ‖(2:ℂ)‖=2 by norm_num]
  ring

private def ginibreCayleyStrictTranspose (k : ℕ) :
    (Σ j : Fin k, {i : Fin k // i < j}) ≃ FlagLowerEntry k where
  toFun p := ⟨p.2.val,p.1,p.2.property⟩
  invFun p := ⟨p.2.val,p.1,p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem prod_ginibreFlagPairs_endpoints {G : Type*} [CommMonoid G] {k : ℕ} (g : Fin k → G) :
    (∏ p : FlagLowerEntry k, g p.1*g p.2.val) = ∏ i, (g i)^(k-1) := by
  classical
  have h₁ : (∏ p : FlagLowerEntry k, g p.1) = ∏ i : Fin k, (g i)^(k-1-i.val) := by
    rw [Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro i _
    change (∏ _j : {j : Fin k // i < j}, g i)=_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_subtype,
      show Finset.univ.filter (fun j : Fin k ↦ i < j)=Finset.Ioi i by ext j; simp,Fin.card_Ioi]
  have h₂ : (∏ p : FlagLowerEntry k, g p.2.val) = ∏ i : Fin k, (g i)^i.val := by
    rw [← (ginibreCayleyStrictTranspose k).prod_comp (fun p : FlagLowerEntry k ↦ g p.2.val),
      Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro i _
    change (∏ _j : {j : Fin k // j < i}, g i)=_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_subtype,
      show Finset.univ.filter (fun j : Fin k ↦ j < i)=Finset.Iio i by ext j; simp,Fin.card_Iio]
  rw [Finset.prod_mul_distrib,h₁,h₂,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_add]
  congr 1
  have hi := i.isLt
  omega

theorem norm_sq_det_ginibreCayleyVandermonde {k : ℕ} (x : Fin k → ℝ) :
    ‖(Matrix.vandermonde (ginibreScalarCayley ∘ x)).det‖^2 =
      4^(Fintype.card (FlagLowerEntry k))*ginibreWeylGaussianWeight x/
        (∏ i, (1+(x i)^2)^(k-1)) := by
  rw [det_ginibreVandermonde_pairs,norm_prod,← Finset.prod_pow]
  simp only [Function.comp_apply,norm_sq_ginibreScalarCayley_sub,Finset.prod_div_distrib,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
  rw [← Finset.prod_mul_distrib,prod_ginibreFlagPairs_endpoints (fun i : Fin k ↦ 1+(x i)^2)]
  simp only [ginibreWeylGaussianWeight,det_ginibreVandermonde_pairs,Finset.prod_pow]

end NHBandPoisson
