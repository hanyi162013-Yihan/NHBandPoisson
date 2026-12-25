module

public import NHBandPoisson.GinibreCayleyGammaIntegrals

/-! The product of the real diagonal and complex border integrals is
the factorial constant for one Cayley rank step. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

theorem lintegral_ginibreCayleyRealRadial {p : ℝ} (hp : (1/2:ℝ) < p) :
    (∫⁻ x : ℝ, ENNReal.ofReal ((1+x^2)^(-p))) =
      ENNReal.ofReal (Real.sqrt Real.pi*Real.Gamma (p-1/2)/Real.Gamma p) := by
  refine lintegral_ginibreCayleyRadial_eq volume (fun x : ℝ ↦ x^2) (by fun_prop)
    (fun x ↦ sq_nonneg _) (Real.sqrt_nonneg _) (by linarith) hp ?_
  intro t ht
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq ht)
    (ae_of_all _ (fun _ ↦ Real.exp_nonneg _)),integral_gaussian,Real.sqrt_div Real.pi_pos.le,
    div_eq_mul_inv,Real.sqrt_eq_rpow t,Real.rpow_neg ht.le]

theorem lintegral_ginibreCayleyComplexRadial (I : Type*) [Fintype I]
    {p : ℝ} (hp : (Fintype.card I:ℝ) < p) :
    (∫⁻ z : I → ℂ, ENNReal.ofReal ((1+∑ i, ‖z i‖^2)^(-p))) =
      ENNReal.ofReal (Real.pi^(Fintype.card I)*Real.Gamma (p-Fintype.card I)/Real.Gamma p) := by
  refine lintegral_ginibreCayleyRadial_eq volume (fun z : I → ℂ ↦ ∑ i, ‖z i‖^2) (by fun_prop)
    (fun _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) (by positivity)
    ((Nat.cast_nonneg (Fintype.card I)).trans_lt hp) hp ?_
  intro t ht
  rw [lintegral_ginibreComplexPiGaussian_scaled I ht,← ENNReal.ofReal_pow (by positivity),
    Real.rpow_neg ht.le,Real.rpow_natCast,div_pow,div_eq_mul_inv]

theorem lintegral_ginibreCayleyRadial_step (n : ℕ) :
    (∫⁻ x : ℝ, ENNReal.ofReal ((1+x^2)^(-(n+1:ℝ)))) *
      (∫⁻ z : Fin n → ℂ, ENNReal.ofReal ((1+∑ i, ‖z i‖^2)^(-(2*(n:ℝ)+1)))) =
      ENNReal.ofReal (Real.pi^(n+1)/(4^n*(n.factorial:ℝ))) := by
  rw [lintegral_ginibreCayleyRealRadial (by linarith [Nat.cast_nonneg (α:=ℝ) n] : (1:ℝ)/2<n+1),
    lintegral_ginibreCayleyComplexRadial (Fin n) (by simp only [Fintype.card_fin]; linarith [Nat.cast_nonneg (α:=ℝ) n]),
    Fintype.card_fin]
  have hΓ₁ : 0 < Real.Gamma ((n:ℝ)+1) := Real.Gamma_pos_of_pos (by positivity)
  have hΓ₂ : 0 < Real.Gamma (2*(n:ℝ)+1) := Real.Gamma_pos_of_pos (by positivity)
  have hDup := Real.Gamma_mul_Gamma_add_half ((n:ℝ)+1/2)
  rw [show (n:ℝ)+1/2+1/2=(n:ℝ)+1 by ring,show 2*((n:ℝ)+1/2)=2*(n:ℝ)+1 by ring,
    show 1-(2*(n:ℝ)+1)= -(2*(n:ℝ)) by ring] at hDup
  have hPow : (2:ℝ)^(-(2*(n:ℝ)))=((4:ℝ)^n)⁻¹ := by
    rw [Real.rpow_neg (by norm_num),show 2*(n:ℝ)=((2*n:ℕ):ℝ) by simp,Real.rpow_natCast,
      pow_mul,show (2:ℝ)^2=4 by norm_num]
  rw [hPow] at hDup
  have hGap : Real.Gamma ((n:ℝ)+1/2) / Real.Gamma (2*(n:ℝ)+1) =
      Real.sqrt Real.pi / ((4:ℝ)^n*Real.Gamma ((n:ℝ)+1)) := by
    apply (div_eq_div_iff hΓ₂.ne' (mul_pos (by positivity) hΓ₁).ne').2
    calc
      _ = (Real.Gamma ((n:ℝ)+1/2)*Real.Gamma ((n:ℝ)+1))*(4:ℝ)^n := by ring
      _ = _ := by
        rw [hDup]
        have h : (4:ℝ)^n ≠ 0 := by positivity
        field_simp [h]
  rw [show (n:ℝ)+1-1/2=(n:ℝ)+1/2 by ring,show 2*(n:ℝ)+1-n=(n:ℝ)+1 by ring]
  have hHalf : 0 < (n:ℝ)+1/2 := by positivity
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  calc
    _ = Real.pi^n*Real.sqrt Real.pi*
      (Real.Gamma ((n:ℝ)+1/2)/Real.Gamma (2*(n:ℝ)+1)) := by
      field_simp [hΓ₁.ne',hΓ₂.ne']
    _ = _ := by
      rw [hGap,Real.Gamma_nat_eq_factorial,pow_succ]
      have he := Real.sq_sqrt Real.pi_pos.le
      field_simp
      nlinarith only [he]

end NHBandPoisson
