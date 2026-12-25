module

public import NHBandPoisson.CrossoverCompactCommutatorQuartic
public import NHBandPoisson.CrossoverCompactInverseQuadratic
public import NHBandPoisson.CrossoverCompactLogDetQuadratic

/-! The ordinary quartic, heat commutator, and determinant quadratic
can be evaluated on the linear inverse with negligible cutoff errors. -/

@[expose] public noncomputable section

open Set Matrix
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 6800000 in
theorem exists_crossoverCompactCorrection_linear_replacement_le
    (hk : 0<k) {qMax : ℝ} (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1) :
    ∃ C δ : ℝ,0<C ∧ 0<δ ∧ ∀ (l : ℕ) (q : ℝ),q∈Icc (0:ℝ) qMax →
      ∀ (ξ : Fin (l+1)→M) (r : ℝ),(∀ i,‖ξ i‖≤r) → r≤δ →
      let p := (finRotate (l+1)).symm
      let a := ginibreAngularIncrementWeight q
      let b := 1-a
      let ζ := ginibreCyclicIncrementTransfer p a b ξ
      let Y := ginibreCyclicLinearFilterInverse p a b (l+1) ζ
      ‖(∑ i,crossoverCompactAngularLogQuartic q (ξ (p i)) (ξ i))-
        (∑ i,crossoverCompactAngularLogQuartic q (Y (p i)) (Y i))‖≤C*(l+1:ℝ)*r^5 ∧
      |(∑ i,crossoverCompactFilterCommutatorSq q (ξ (p i)) (ξ i))-
        (∑ i,crossoverCompactFilterCommutatorSq q (Y (p i)) (Y i))|≤C*(l+1:ℝ)*r^5 ∧
      |crossoverCompactLogDetQuadratic p ξ-crossoverCompactLogDetQuadratic p Y|≤C*(l+1:ℝ)*r^3 := by
  obtain ⟨A,δ,hA,hδ,hInverse⟩ := exists_norm_crossoverCompactInverse_sub_quadratic_le hk hqMax₀ hqMax₁
  obtain ⟨D,hD,hScalar⟩ := exists_ginibreAngularIncrementWeight_abs_bound hqMax₀ hqMax₁
  let H := max 1 A
  let S := 1+20*(k:ℝ)*H^3*A+16*(k:ℝ)^2*D^4*H^3*A+(8/3:ℝ)*(k:ℝ)^2*D^2*H*A
  have hH : 0≤H := zero_le_one.trans (le_max_left _ _)
  have hD₀ : 0≤D := zero_le_one.trans hD
  have hS : 0<S := by dsimp only [S]; positivity
  have hSP : 20*(k:ℝ)*H^3*A≤S := by
    dsimp only [S]
    have h₁ : 0≤16*(k:ℝ)^2*D^4*H^3*A := by positivity
    have h₂ : 0≤(8/3:ℝ)*(k:ℝ)^2*D^2*H*A := by positivity
    linarith only [h₁,h₂]
  have hSK : 16*(k:ℝ)^2*D^4*H^3*A≤S := by
    dsimp only [S]
    have h₁ : 0≤20*(k:ℝ)*H^3*A := by positivity
    have h₂ : 0≤(8/3:ℝ)*(k:ℝ)^2*D^2*H*A := by positivity
    linarith only [h₁,h₂]
  have hSF : (8/3:ℝ)*(k:ℝ)^2*D^2*H*A≤S := by
    dsimp only [S]
    have h₁ : 0≤20*(k:ℝ)*H^3*A := by positivity
    have h₂ : 0≤16*(k:ℝ)^2*D^4*H^3*A := by positivity
    linarith only [h₁,h₂]
  refine ⟨S,δ,hS,hδ,?_⟩
  intro l q hq ξ r hξ hr p a b ζ Y
  obtain ⟨hY,_,hDiff,_⟩ := hInverse l q hq ξ r hξ hr
  have hr₀ : 0≤r := (norm_nonneg (ξ 0)).trans (hξ 0)
  have hR (i : Fin (l+1)) : ‖ξ i‖≤H*r :=
    (hξ i).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 A) hr₀)
  have hRY (i : Fin (l+1)) : ‖Y i‖≤H*r :=
    (hY i).trans (mul_le_mul_of_nonneg_right (le_max_right 1 A) hr₀)
  let P (z : Fin (l+1)→M) (i : Fin (l+1)) := crossoverCompactAngularLogQuartic q (z (p i)) (z i)
  let K (z : Fin (l+1)→M) (i : Fin (l+1)) := crossoverCompactFilterCommutatorSq q (z (p i)) (z i)
  have hP (i : Fin (l+1)) : ‖P ξ i-P Y i‖≤(20*(k:ℝ)*H^3*A)*r^5 :=
    (norm_crossoverCompactAngularLogQuartic_sub_le hk hq.1 (hq.2.trans hqMax₁.le)
      _ _ _ _ (hR (p i)) (hR i) (hRY (p i)) (hRY i) (hDiff (p i)) (hDiff i)).trans_eq (by ring)
  have hK (i : Fin (l+1)) : |K ξ i-K Y i|≤(16*(k:ℝ)^2*D^4*H^3*A)*r^5 := by
    obtain ⟨ha,hb⟩ := hScalar q hq
    have hWeight : (a*b)^2≤D^4 := by
      have h : |a*b|≤D^2 := by
        rw [abs_mul,pow_two]
        exact mul_le_mul ha hb (abs_nonneg _) hD₀
      have ht := pow_le_pow_left₀ (abs_nonneg _) h 2
      rwa [sq_abs,← pow_mul] at ht
    simp only [K,crossoverCompactFilterCommutatorSq_eq,← mul_sub,abs_mul]
    rw [abs_of_nonneg (sq_nonneg (ginibreAngularIncrementWeight q*(1-ginibreAngularIncrementWeight q)))]
    have h := abs_ginibreHilbertSchmidtSq_commutator_sub_le hk _ _ _ _
      (hR (p i)) (hR i) (hRY (p i)) (hRY i) (hDiff (p i)) (hDiff i)
    exact (mul_le_mul hWeight h (abs_nonneg _) (by positivity)).trans_eq (by ring)
  let a₀ := ginibreAngularIncrementWeight 0
  let b₀ := 1-a₀
  let F (z : Fin (l+1)→M) (i : Fin (l+1)) := a₀ • z (p i)+b₀ • z i
  obtain ⟨ha₀,hb₀⟩ := hScalar 0 (show (0:ℝ)∈Icc 0 qMax from ⟨le_rfl,hqMax₀⟩)
  have hFN (z : Fin (l+1)→M) {s : ℝ} (hs : 0≤s) (hz : ∀ i,‖z i‖≤s) (i : Fin (l+1)) :
      ‖F z i‖≤2*D*s := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (add_le_add (mul_le_mul ha₀ (hz _) (norm_nonneg _) hD₀)
      (mul_le_mul hb₀ (hz _) (norm_nonneg _) hD₀)).trans_eq (by ring)
  have hF (i : Fin (l+1)) :
      |ginibreHilbertSchmidtSq (F ξ i)-ginibreHilbertSchmidtSq (F Y i)|≤(8*(k:ℝ)^2*D^2*H*A)*r^3 := by
    have hSub : F ξ i-F Y i=F (ξ-Y) i := by
      simp only [F,Pi.sub_apply,smul_sub]
      abel
    have h := abs_ginibreHilbertSchmidtSq_sub_le (F ξ i) (F Y i)
    rw [hSub] at h
    refine h.trans ?_
    calc
      _ ≤ (k:ℝ)^2*(2*D*(H*r)+2*D*(H*r))*(2*D*(A*r^2)) := by
        gcongr
        · exact hFN ξ (by positivity) hR i
        · exact hFN Y (by positivity) hRY i
        · exact hFN (ξ-Y) (by positivity) hDiff i
      _ = _ := by ring
  have hSumLe (C v : ℝ) (hC : C≤S) (hv : 0≤v) :
      (∑ _i : Fin (l+1),C*v)≤S*(l+1:ℝ)*v := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by positivity : 0≤(l+1:ℝ))) hv
    nlinarith only [h]
  refine ⟨?_,?_,?_⟩
  · change ‖(∑ i,P ξ i)-(∑ i,P Y i)‖≤_
    rw [← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hP i).trans
      (hSumLe _ _ hSP (by positivity)))
  · change |(∑ i,K ξ i)-(∑ i,K Y i)|≤_
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hK i).trans
      (hSumLe _ _ hSK (by positivity)))
  · change |(-(1/3:ℝ))*(∑ i,ginibreHilbertSchmidtSq (F ξ i))-
      (-(1/3:ℝ))*(∑ i,ginibreHilbertSchmidtSq (F Y i))|≤_
    rw [← mul_sub,abs_mul,abs_of_neg (by norm_num : -(1/3:ℝ)<0),neg_neg,← Finset.sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ hF i)) (by norm_num)).trans ?_
    rw [Finset.mul_sum]
    have h := hSumLe ((8/3:ℝ)*(k:ℝ)^2*D^2*H*A) (r^3) hSF (by positivity)
    convert h using 1
    apply Finset.sum_congr rfl
    intro i _
    ring

end NHBandPoisson
