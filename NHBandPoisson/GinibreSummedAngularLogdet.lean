module

public import NHBandPoisson.GinibreSummedAngularLog
public import NHBandPoisson.GinibreIncrementLinearError

/-! The finite-rank log-determinant correction has a quadratic
summed bound because its linear parts telescope. -/

@[expose] public noncomputable section

open Matrix Set
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

theorem exists_norm_ginibreSummedOrdinaryAngularLog_zero (k : ℕ) (hk : 0<k) :
    ∃ δ C : ℝ, 0<δ ∧ 0<C ∧ ∀ {J : Type} [Fintype J] (p : J ≃ J)
      (ξ : J → Matrix (Fin k) (Fin k) ℂ), (∀ i, (ξ i).IsHermitian ∧ ‖ξ i‖≤δ) →
      ‖∑ i, ginibreOrdinaryAngularLog 0 (ξ (p i)) (ξ i)‖≤C*∑ i, ‖ξ i‖^2 := by
  obtain ⟨δ,C₀,hδ,hδ₁,hC₀,hLog⟩ := exists_norm_ginibreSummedOrdinaryAngularLog_remainder k hk
  obtain ⟨B,hB,hWeight⟩ := exists_ginibreAngularIncrementWeight_abs_bound
    (qMax:=0) le_rfl zero_lt_one
  let K := (k:ℝ)^2*(2*B)^2
  have hB₀ : 0<B := zero_lt_one.trans_le hB
  refine ⟨δ,C₀+2*K/3+(4*(k:ℝ))/54,hδ,by positivity,?_⟩
  intro J _ p ξ hξ
  let β₀ := ginibreAngularIncrementWeight 0
  let β₁ := 1-β₀
  let Z (i : J) := β₀ • ξ (p i)+β₁ • ξ i
  let R (i : J) := max ‖ξ (p i)‖ ‖ξ i‖
  let V := ∑ i : J, ‖ξ i‖^2
  let Q : ℝ := -(1/3)*(∑ i : J, ginibreHilbertSchmidtSq (Z i))
  let Φ := ∑ i : J, (ginibreAngularLogCubic 0 (ξ (p i)) (ξ i)).im
  have hR (i : J) : 0≤R i := (norm_nonneg _).trans (le_max_left _ _)
  have hR₁ (i : J) : R i≤1 := (max_le (hξ _).2 (hξ _).2).trans hδ₁
  have hPow (i : J) : (R i)^2≤‖ξ (p i)‖^2+‖ξ i‖^2 := by
    rcases le_total ‖ξ (p i)‖ ‖ξ i‖ with hh | hh
    · unfold R
      rw [max_eq_right hh]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · unfold R
      rw [max_eq_left hh]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have hV : (∑ i : J, (R i)^2)≤2*V := by
    refine (Finset.sum_le_sum (fun i _ ↦ hPow i)).trans_eq ?_
    rw [Finset.sum_add_distrib,p.sum_comp (fun i ↦ ‖ξ i‖^2)]
    unfold V
    ring
  have hZ (i : J) : ‖Z i‖≤2*B*R i := by
    obtain ⟨h₀,h₁⟩ := hWeight 0 (Set.mem_Icc.mpr ⟨le_rfl,le_rfl⟩)
    unfold Z
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul,Real.norm_eq_abs]
    have hA : |β₀| *‖ξ (p i)‖≤B*R i :=
      mul_le_mul h₀ (le_max_left _ _) (norm_nonneg _) hB₀.le
    have hB' : |β₁| *‖ξ i‖≤B*R i :=
      mul_le_mul h₁ (le_max_right _ _) (norm_nonneg _) hB₀.le
    exact (add_le_add hA hB').trans_eq (by ring)
  have hQQ : ∑ i : J, ginibreHilbertSchmidtSq (Z i)≤2*K*V := by
    calc
      _ ≤ ∑ i : J, K*(R i)^2 := by
        apply Finset.sum_le_sum
        intro i _
        refine (ginibreHilbertSchmidtSq_le_operator (Z i)).trans ?_
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hZ i) 2)
          (by positivity)).trans_eq (by unfold K; ring)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left hV (by positivity)).trans_eq (by ring)
  have hQ : ‖(Q:ℂ)‖≤(2*K/3)*V := by
    have hQ₀ : Q≤0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (Finset.sum_nonneg (fun i _ ↦ ginibreHilbertSchmidtSq_nonneg' (Z i)))
    rw [Complex.norm_real,Real.norm_of_nonpos hQ₀]
    unfold Q
    nlinarith only [hQQ]
  have hPhi : Complex.I*(Φ:ℂ)=(Complex.I/54)*∑ i : J, ginibreAngularMixedCubic (ξ (p i)) (ξ i) := by
    trans ∑ i, ginibreAngularLogCubic 0 (ξ (p i)) (ξ i)
    · unfold Φ
      rw [Complex.ofReal_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ ↦
        (ginibreAngularLogCubic_eq_imaginary 0 _ _ (hξ (p i)).1 (hξ i).1).symm)
    · exact sum_ginibreAngularLogCubic_eq_mixed p 0 ξ
  have hP : ‖Complex.I*(Φ:ℂ)‖≤(4*(k:ℝ)/54)*V := by
    rw [hPhi,norm_mul,norm_div,Complex.norm_I,Complex.norm_ofNat]
    have hh : ‖∑ i : J, ginibreAngularMixedCubic (ξ (p i)) (ξ i)‖≤2*(k:ℝ)*(2*V) := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ i : J, 2*(k:ℝ)*(R i)^2 := by
          apply Finset.sum_le_sum
          intro i _
          exact (norm_ginibreAngularMixedCubic_le _ _ (le_max_left _ _) (le_max_right _ _)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (hR i) (hR₁ i) (by omega)) (by positivity))
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hV (by positivity)
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)
  have he := hLog p ξ hξ 0 le_rfl zero_lt_one
  simp only [sub_zero] at he
  have hError : ‖(∑ i, ginibreOrdinaryAngularLog 0 (ξ (p i)) (ξ i))-((Q:ℂ)+Complex.I*(Φ:ℂ))‖≤C₀*V := by
    apply he.trans
    apply mul_le_mul_of_nonneg_left _ hC₀.le
    exact Finset.sum_le_sum (fun i _ ↦
      pow_le_pow_of_le_one (norm_nonneg _) ((hξ i).2.trans hδ₁) (by omega))
  calc
    _ ≤ ‖(∑ i, ginibreOrdinaryAngularLog 0 (ξ (p i)) (ξ i))-((Q:ℂ)+Complex.I*(Φ:ℂ))‖+
        ‖(Q:ℂ)+Complex.I*(Φ:ℂ)‖ := norm_le_norm_sub_add _ _
    _ ≤ C₀*V+((2*K/3)*V+(4*(k:ℝ)/54)*V) := add_le_add hError ((norm_add_le _ _).trans (add_le_add hQ hP))
    _ = _ := by unfold V; ring

end NHBandPoisson
