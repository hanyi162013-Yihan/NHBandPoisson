module

public import NHBandPoisson.CrossoverRankOneRegularAngularEnvelope

/-! A common gamma normalization for any retained set of angular sites. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

def crossoverRankOneRegularAngularEnergy (q p x : ℝ) : ℝ :=
  let T := crossoverRankOneAngularFactor p x
  Neg.neg (Complex.log T+(q:ℂ)*(T⁻¹-1)).re

theorem exists_crossoverRankOneRegularAngularProduct_le {q₀ : ℝ} (hq₀ : 0≤q₀) (hq₁ : q₀<1) :
    ∃ η r C : ℝ, 0<η ∧ 0<r ∧ r<1 ∧ 0<C ∧ ∃ N : ℕ,
      ∀ n≥N, ∀ {q : ℝ}, 0≤q → q≤q₀ →
      ∀ {J : Type} (I : Finset J) (p x : J → ℝ), (∀ i ∈ I, |p i|+|x i|≤η) →
      let W := (n+1:ℝ)
      let T i := crossoverRankOneAngularFactor (p i) (x i)
      let M i := crossoverRankOneRadialMoment n 0 W (q:ℂ) (T i)
      ‖∏ i ∈ I, M i‖ ≤ crossoverRadialGammaConstant n W q^I.card *
        Real.exp ((I.card:ℝ)*C*r^(n+1) +
          ∑ i ∈ I, (-W*crossoverRankOneRegularAngularEnergy q (p i) (x i) +
            (2/3)*((p i)^2+(x i)^2))) := by
  obtain ⟨η,r,C,hη,hr,hr',hC,N,H⟩ := exists_crossoverRankOneRadialProduct_regular hq₀ hq₁
  refine ⟨min η 1,r,C,lt_min hη zero_lt_one,hr,hr',hC,N,?_⟩
  intro n hn q hq hq' J I p x hsmall W T M
  let K := crossoverRadialGammaConstant n W q
  let L (i : J) := crossoverRankOneAngularLogWeight W q (T i)
  let B := crossoverRankOneRadialCommonFactor n q ^ I.card * Complex.exp (∑ i ∈ I, L i)
  have hK : 0 < K := by unfold K W crossoverRadialGammaConstant; positivity
  have hK' : ‖crossoverRankOneRadialCommonFactor n q‖ = K :=
    norm_crossoverRankOneRadialCommonFactor n q
  have hB : B ≠ 0 := by
    unfold B
    exact mul_ne_zero (pow_ne_zero _ (norm_pos_iff.mp (hK'.symm ▸ hK))) (Complex.exp_ne_zero _)
  have h := H n hn hq hq' (fun i : I ↦ p i) (fun i : I ↦ x i)
    (fun i ↦ (hsmall i i.property).trans (min_le_left _ _))
  change ‖(∏ i : I, M i.val)/(crossoverRankOneRadialCommonFactor n q ^
    Fintype.card I * Complex.exp (∑ i : I, L i.val))-1‖ ≤
      Real.exp ((Fintype.card I:ℝ)*C*r^(n+1))-1 at h
  simp only [Fintype.card_coe,Finset.prod_coe_sort,Finset.sum_coe_sort] at h
  change ‖(∏ i ∈ I, M i)/B-1‖ ≤ _ at h
  have hRatio : ‖(∏ i ∈ I, M i)/B‖ ≤ Real.exp ((I.card:ℝ)*C*r^(n+1)) := by
    have hAdd := norm_add_le ((∏ i ∈ I, M i)/B-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at hAdd
    linarith only [h,hAdd]
  have hL (i : J) (hi : i ∈ I) :
      (L i).re ≤ -W*crossoverRankOneRegularAngularEnergy q (p i) (x i) +
        (2/3)*((p i)^2+(x i)^2) := by
    have hExp := norm_exp_crossoverRankOneAngularLogWeight_le (q := q) (W := W)
      ((hsmall i hi).trans (min_le_right _ _))
    change ‖Complex.exp (L i)‖ ≤ _ at hExp
    rw [Complex.norm_exp] at hExp
    apply (Real.exp_le_exp.mp hExp).trans_eq
    unfold crossoverRankOneRegularAngularEnergy
    ring
  have hBound : ‖B‖ ≤ K^I.card *
      Real.exp (∑ i ∈ I, (-W*crossoverRankOneRegularAngularEnergy q (p i) (x i) +
        (2/3)*((p i)^2+(x i)^2))) := by
    rw [show ‖B‖=K^I.card*Real.exp (∑ i ∈ I, (L i).re) by
      simp only [B,norm_mul,norm_pow,hK',Complex.norm_exp,Complex.re_sum]]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (Finset.sum_le_sum hL)) (by positivity)
  calc
    _ = ‖(∏ i ∈ I, M i)/B‖*‖B‖ := by rw [← norm_mul,div_mul_cancel₀ _ hB]
    _ ≤ _ := (mul_le_mul hRatio hBound (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (by
      rw [Real.exp_add]
      ring)

end NHBandPoisson
