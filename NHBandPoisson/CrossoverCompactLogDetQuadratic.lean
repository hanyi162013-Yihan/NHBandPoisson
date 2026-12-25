module

public import NHBandPoisson.GinibreSummedAngularLogdet

/-! The unscaled log determinant keeps its quadratic term on the
compact cyclic chart. The linear term telescopes and the error is cubic. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def crossoverCompactLogDetQuadratic {J : Type*} [Fintype J] (p : J ≃ J) (ξ : J→M) : ℝ :=
  let a := ginibreAngularIncrementWeight 0
  let b := 1-a
  (-(1/3:ℝ))*(∑ i,ginibreHilbertSchmidtSq (a • ξ (p i)+b • ξ i))

theorem exists_norm_sum_ginibreOrdinaryAngularLog_zero_sub_quadratic_le (hk : 0<k) :
    ∃ C δ : ℝ,0<C ∧ 0<δ ∧ ∀ {J : Type} [Fintype J] (p : J ≃ J)
      (ξ : J→M) (_hξ : ∀ i,(ξ i).IsHermitian) {r : ℝ},0≤r → r≤δ → (∀ i,‖ξ i‖≤r) →
      ‖(∑ i,ginibreOrdinaryAngularLog 0 (ξ (p i)) (ξ i))-
        (crossoverCompactLogDetQuadratic p ξ:ℂ)‖≤C*(Fintype.card J:ℝ)*r^3 := by
  obtain ⟨δ,A,hδ,hδ₁,hA,hLog⟩ := exists_norm_ginibreSummedOrdinaryAngularLog_remainder k hk
  refine ⟨A+2*(k:ℝ)/54,δ,by positivity,hδ,?_⟩
  intro J _ p ξ hξ r hr hrδ hNorm
  let T : ℂ := Complex.I/54*∑ i,ginibreAngularMixedCubic (ξ (p i)) (ξ i)
  let Q := crossoverCompactLogDetQuadratic p ξ
  let S := ∑ i,ginibreOrdinaryAngularLog 0 (ξ (p i)) (ξ i)
  let Φ := ∑ i,(ginibreAngularLogCubic 0 (ξ (p i)) (ξ i)).im
  have hT : Complex.I*(Φ:ℂ)=T := by
    calc
      _ = ∑ i,ginibreAngularLogCubic 0 (ξ (p i)) (ξ i) := by
        unfold Φ
        rw [Complex.ofReal_sum,Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦
          (ginibreAngularLogCubic_eq_imaginary 0 _ _ (hξ _) (hξ _)).symm
      _ = T := sum_ginibreAngularLogCubic_eq_mixed p 0 ξ
  have hL := hLog p ξ (fun i ↦ ⟨hξ i,(hNorm i).trans hrδ⟩) 0 le_rfl zero_lt_one
  have hL' : ‖S-((Q:ℂ)+T)‖≤A*∑ i,‖ξ i‖^4 := by
    rw [← hT]
    simpa only [Q,crossoverCompactLogDetQuadratic,sub_zero,S,Φ] using hL
  have hr₁ := hrδ.trans hδ₁
  have hFour : (∑ i,‖ξ i‖^4)≤(Fintype.card J:ℝ)*r^3 := by
    calc
      _ ≤ ∑ _ : J,r^3 := Finset.sum_le_sum fun i _ ↦
        (pow_le_pow_left₀ (norm_nonneg _) (hNorm i) 4).trans (pow_le_pow_of_le_one hr hr₁ (by decide))
      _ = _ := by simp [nsmul_eq_mul]
  have hCub : ‖∑ i,ginibreAngularMixedCubic (ξ (p i)) (ξ i)‖≤(Fintype.card J:ℝ)*(2*(k:ℝ)*r^3) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
      norm_ginibreAngularMixedCubic_le _ _ (hNorm _) (hNorm i)).trans_eq (by simp [nsmul_eq_mul]))
  have hTN : ‖T‖≤(2*(k:ℝ)/54)*(Fintype.card J:ℝ)*r^3 := by
    dsimp only [T]
    rw [norm_mul,norm_div,Complex.norm_I,Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left hCub (by positivity)).trans_eq (by ring)
  change ‖S-(Q:ℂ)‖≤_
  rw [show S-(Q:ℂ)=(S-((Q:ℂ)+T))+T by abel]
  exact (norm_add_le _ _).trans ((add_le_add (hL'.trans
    (mul_le_mul_of_nonneg_left hFour hA.le)) hTN).trans_eq (by ring))

end NHBandPoisson
