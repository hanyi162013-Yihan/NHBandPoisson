module

public import NHBandPoisson.CrossoverArcPhysicalRadialMean
public import NHBandPoisson.CrossoverRankOneRegularRadials
public import NHBandPoisson.CrossoverRankOneRadialNormalization

/-! In the centered regular angular chart the exact companion radial
mean approaches one and the ordinary product has a site-dependent exponential. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

def crossoverArcCompanionOrdinaryApprox {l : ℕ} (k : ℕ) (a g : Fin (l+1)→ℂ) (w : ℂ)
    (y : Fin (l+1)→ℝ) (i : Fin (l+1)) : ℂ :=
  let W := (k+1:ℝ)
  let T := crossoverRankOneAngularFactor (y ((finRotate (l+1)).symm i)) (y i)
  (k.factorial:ℂ)*(W:ℂ)⁻¹^k*T^k*Complex.exp ((W:ℂ)*(‖a i+w*g i‖^2:ℝ)/T)

theorem exists_crossoverArcCompanionRadialMean_regular :
    ∃ η r C : ℝ, 0<η ∧ 0<r ∧ r<1 ∧ 0<C ∧ ∃ N : ℕ,
      ∀ k≥N, ∀ l : ℕ, ∀ (a g : Fin (l+1)→ℂ) (w : ℂ) (y : Fin (l+1)→ℝ) (i : Fin (l+1)),
      ‖a i+w*g i‖^2≤1/2 → |y ((finRotate (l+1)).symm i)|+|y i|≤η →
      crossoverArcCompanionRadialMoment k 0 a g w y i≠0 ∧
      ‖crossoverArcCompanionRadialMoment k 0 a g w y i/crossoverArcCompanionOrdinaryApprox k a g w y i-1‖
        ≤C*r^(k+1) ∧
      ‖crossoverArcCompanionRadialMean k a g w y i-1‖≤2*‖a i+w*g i‖^2+2*r^(k+1) := by
  obtain ⟨η,r,C,hη,hr,hr',hC,N,H⟩ := exists_crossoverRankOneRadialMoments_regular
    (q₀:=1/2) (by norm_num) (by norm_num)
  refine ⟨min η 1,r,C,lt_min hη zero_lt_one,hr,hr',hC,N,?_⟩
  intro k hk l a g w y i hq hy
  let q : ℝ := ‖a i+w*g i‖^2
  let p := y ((finRotate (l+1)).symm i)
  let x := y i
  let T := crossoverRankOneAngularFactor p x
  have hT : ‖T-1‖≤1/2 := by
    change ‖crossoverRankOneAngularFactor p x-1‖≤_
    exact (norm_crossoverRankOneAngularFactor_sub_one_le p x).trans
      (by linarith only [hy.trans (min_le_right η 1)])
  have hT₀ : 1/2≤‖T‖ := by
    have h := norm_add_le T (1-T)
    rw [add_sub_cancel,norm_one,norm_sub_rev] at h
    linarith
  have hQ : ‖(q:ℂ)/T‖≤2*q := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    exact (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hT₀)).mpr (by
      nlinarith only [mul_nonneg (sq_nonneg ‖a i+w*g i‖) (sub_nonneg.mpr hT₀)])
  obtain ⟨hR,hNZ,hMean⟩ := H k hk (q:=q) (sq_nonneg _) hq (hy.trans (min_le_left η 1))
  refine ⟨hNZ,hR,?_⟩
  let M := crossoverArcCompanionRadialMean k a g w y i
  change ‖M-(1-(q:ℂ)/T)‖≤2*r^(k+1) at hMean
  change ‖M-1‖≤2*q+2*r^(k+1)
  have hD : M-1=(M-(1-(q:ℂ)/T))-(q:ℂ)/T := by ring
  rw [hD]
  exact (norm_sub_le _ _).trans ((add_le_add hMean hQ).trans_eq (add_comm _ _))

theorem crossoverArcCompanionOrdinaryApprox_eq_center_mul_exp {l : ℕ}
    (k : ℕ) (a g : Fin (l+1)→ℂ) (w : ℂ) (y : Fin (l+1)→ℝ)
    (hT : ∀ i,crossoverRankOneAngularFactor (y ((finRotate (l+1)).symm i)) (y i)≠0) :
    (∏ i,crossoverArcCompanionOrdinaryApprox k a g w y i)=
      crossoverRankOneOrdinaryRadialProduct k 0 y*
        Complex.exp (∑ i,((k+1:ℝ):ℂ)*(‖a i+w*g i‖^2:ℝ)/
          crossoverRankOneAngularFactor (y ((finRotate (l+1)).symm i)) (y i)) := by
  let T (i : Fin (l+1)) := crossoverRankOneAngularFactor (y ((finRotate (l+1)).symm i)) (y i)
  let W := (k+1:ℝ)
  have h (i : Fin (l+1)) : crossoverRankOneRadialMoment k 0 W 0 (T i)=
      (k.factorial:ℂ)*(W:ℂ)⁻¹^k*T i^k := by
    rw [crossoverRankOneRadialMoment_zero_eq_truncatedExp _ (by positivity : W≠0) _ _ (hT i)]
    suffices crossoverTruncatedExp k 0=1 by simp only [mul_zero,zero_div,this,mul_one,T]
    cases k with
    | zero => simp [crossoverTruncatedExp]
    | succ n =>
      unfold crossoverTruncatedExp
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj
        simp [zero_pow hj]
      · simp
  unfold crossoverArcCompanionOrdinaryApprox crossoverRankOneOrdinaryRadialProduct
  simp only [Complex.ofReal_zero]
  simp_rw [show ∀ i : Fin (l+1), crossoverRankOneRadialMoment k 0 (k+1:ℝ) 0
      (crossoverRankOneAngularFactor (y ((finRotate (l+1)).symm i)) (y i))=
        (k.factorial:ℂ)*((k+1:ℝ):ℂ)⁻¹^k*
          (crossoverRankOneAngularFactor (y ((finRotate (l+1)).symm i)) (y i))^k from h]
  rw [Complex.exp_sum,← Finset.prod_mul_distrib]

end NHBandPoisson
