module

public import NHBandPoisson.CrossoverCompactHaarSecondOrder

/-! The local Haar power-map ratio has a quadratic log correction,
with error bounded by an arbitrarily small multiple of the quadratic energy. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "V" => (Fin k×Fin k→ℝ)

theorem crossoverCompactHaarLogQuadratic_smul (b : ℝ) (x : V) :
    crossoverCompactHaarLogQuadratic (b • x)=b^2*crossoverCompactHaarLogQuadratic x := by
  let D := iteratedFDeriv ℝ 2 (Real.log ∘ @ginibreExponentialChartDensity k) (0:V)
  have h := D.toMultilinearMap.map_smul_univ (fun _ ↦ b) (fun _ ↦ x)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    ContinuousMultilinearMap.coe_coe] at h
  change (1/2:ℝ)*D (fun _ ↦ b • x)=b^2*((1/2:ℝ)*D (fun _ ↦ x))
  rw [h]
  ring

theorem abs_crossoverCompactHaarLogQuadratic_le (x : V) :
    |crossoverCompactHaarLogQuadratic x|≤
      (‖iteratedFDeriv ℝ 2 (Real.log ∘ @ginibreExponentialChartDensity k) (0:V)‖/2)*‖x‖^2 := by
  let D := iteratedFDeriv ℝ 2 (Real.log ∘ @ginibreExponentialChartDensity k) (0:V)
  have h := D.le_opNorm (fun _ ↦ x)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Real.norm_eq_abs] at h
  change |(1/2:ℝ)*D (fun _ ↦ x)|≤(‖D‖/2)*‖x‖^2
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring)

theorem abs_crossoverCompactHaarLogQuadratic_sub_le (x y : V) :
    |crossoverCompactHaarLogQuadratic x-crossoverCompactHaarLogQuadratic y|≤
      ‖iteratedFDeriv ℝ 2 (Real.log ∘ @ginibreExponentialChartDensity k) (0:V)‖ *
        max ‖x‖ ‖y‖ * ‖x-y‖ := by
  let H := iteratedFDeriv ℝ 2 (Real.log ∘ @ginibreExponentialChartDensity k) (0:V)
  have h := H.norm_image_sub_le (fun _ ↦ x) (fun _ ↦ y)
  rw [show (fun _ : Fin 2 ↦ x)-(fun _ : Fin 2 ↦ y)=(fun _ : Fin 2 ↦ x-y) from rfl,
    pi_norm_const,pi_norm_const,pi_norm_const,Fintype.card_fin] at h
  change ‖H (fun _ ↦ x)-H (fun _ ↦ y)‖≤‖H‖*2*(max ‖x‖ ‖y‖)^1*‖x-y‖ at h
  rw [pow_one] at h
  change |(1/2:ℝ)*H (fun _ ↦ x)-(1/2:ℝ)*H (fun _ ↦ y)|≤_
  rw [← mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2),← Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring)

theorem exists_abs_sum_crossoverCompactHaarPowerLog_sub_quadratic_le
    (k₀ : ℕ) {D ε : ℝ} (hD : 1≤D) (hε : 0<ε) :
    ∃ δ>0,∀ {J : Type} [Fintype J] (x : J→Fin k₀×Fin k₀→ℝ) (b : ℝ),
      |b|≤D → (∀ i,‖x i‖<δ) →
      |(∑ i,(Real.log (ginibreExponentialChartDensity (b • x i))-Real.log (ginibreExponentialChartDensity (x i))))-
        (b^2-1)*∑ i,crossoverCompactHaarLogQuadratic (x i)|≤ε*∑ i,‖x i‖^2 := by
  let e := ε/(1+D^2)
  have he : 0<e := div_pos hε (by positivity)
  have hD₀ := zero_lt_one.trans_le hD
  obtain ⟨r,hr,hQuadratic⟩ := exists_abs_ginibreExponentialChartLog_sub_quadratic_le k₀ he
  refine ⟨r/D,div_pos hr hD₀,?_⟩
  intro J _ x b hb hx
  let H := Real.log ∘ @ginibreExponentialChartDensity k₀
  let Q := @crossoverCompactHaarLogQuadratic k₀
  let S (i : J) := H (b • x i)-H (x i)-(b^2-1)*Q (x i)
  have hSr (i : J) : ‖x i‖<r := (hx i).trans_le (div_le_self hr.le hD)
  have hSb (i : J) : ‖b • x i‖<r := by
    rw [norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ D*‖x i‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ < _ := by rw [mul_comm]; exact (lt_div_iff₀ hD₀).mp (hx i)
  have hPoint (i : J) : |S i|≤ε*‖x i‖^2 := by
    have hEq : S i=(H (b • x i)-H 0-Q (b • x i))-(H (x i)-H 0-Q (x i)) := by
      have h : Q (b • x i)=b^2*Q (x i) := crossoverCompactHaarLogQuadratic_smul b (x i)
      rw [h]
      dsimp only [S]
      ring
    rw [hEq]
    have hBound : ‖b • x i‖^2≤D^2*‖x i‖^2 := by
      rw [norm_smul,mul_pow,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hb 2) (sq_nonneg _)
    have h : e*(D^2*‖x i‖^2)+e*‖x i‖^2=ε*‖x i‖^2 := by
      dsimp only [e]
      field_simp
      ring
    exact (abs_sub _ _).trans ((add_le_add ((hQuadratic _ (hSb i)).trans
      (mul_le_mul_of_nonneg_left hBound he.le)) (hQuadratic _ (hSr i))).trans_eq h)
  have hSum : (∑ i,S i)=(∑ i,(H (b • x i)-H (x i)))-(b^2-1)*∑ i,Q (x i) := by
    simp only [S,Finset.sum_sub_distrib,Finset.mul_sum]
  change |(∑ i,(H (b • x i)-H (x i)))-(b^2-1)*∑ i,Q (x i)|≤_
  rw [← hSum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hPoint i).trans_eq
    (Finset.mul_sum _ _ _).symm)

end NHBandPoisson
