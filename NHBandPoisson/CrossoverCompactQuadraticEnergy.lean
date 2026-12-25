module

public import NHBandPoisson.CrossoverCompactBCHEnergyRemainder
public import NHBandPoisson.GinibreSummedAngularLog
public import NHBandPoisson.GinibreIncrementLinearError

/-! Rewriting the cyclic compact Hessian in the nonlinear heat increments
adds a real commutator quartic to the quadratic heat energy. -/

@[expose] public noncomputable section

open Matrix Set
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def crossoverCompactFilterCommutatorSq (q : ℝ) (X Y : M) : ℝ :=
  let a := ginibreAngularIncrementWeight q • X
  let b := (1-ginibreAngularIncrementWeight q) • Y
  ginibreHilbertSchmidtSq (a*b-b*a)

set_option maxHeartbeats 2100000 in
theorem exists_norm_sum_crossoverCompactQuadraticEnergy_sub_quartic_le (hk : 0<k)
    {qMax : ℝ} (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1) :
    ∃ C δ : ℝ,0<C ∧ 0<δ ∧ ∀ {J : Type} [Fintype J] (p : J ≃ J)
      (ξ : J→M) (_hξ : ∀ i,(ξ i).IsHermitian) {q r : ℝ},q∈Icc (0:ℝ) qMax →
      0≤r → (∀ i,‖ξ i‖≤r) → r≤δ →
      let ζ := ginibreCyclicIncrementTransfer p (ginibreAngularIncrementWeight q)
        (1-ginibreAngularIncrementWeight q) ξ
      let H : ℝ := -((1-q)/3)*((∑ i,ginibreHilbertSchmidtSq (ζ i))+
        (∑ i,crossoverCompactFilterCommutatorSq q (ξ (p i)) (ξ i))/12)
      ‖(∑ i,ginibreAngularLogQuadratic q (ξ (p i)) (ξ i))-(H:ℂ)‖≤C*(Fintype.card J:ℝ)*r^5 := by
  obtain ⟨A,d,hA,hd,hBCH⟩ := exists_abs_ginibreHilbertSchmidtSq_logProduct_commutator_quintic_le hk
  obtain ⟨B,hB,hWeight⟩ := exists_ginibreAngularIncrementWeight_abs_bound hqMax₀ hqMax₁
  have hB₀ : 0<B := zero_lt_one.trans_le hB
  refine ⟨A*B^5,d/B,by positivity,div_pos hd hB₀,?_⟩
  intro J _ p ξ hξ q r hq hr hNorm hrδ ζ H
  let β₀ := ginibreAngularIncrementWeight q
  let β₁ := 1-β₀
  let L (i : J) := ginibreHilbertSchmidtSq (β₀ • ξ (p i)+β₁ • ξ i)
  let K (i : J) := crossoverCompactFilterCommutatorSq q (ξ (p i)) (ξ i)
  let Z (i : J) := ginibreHilbertSchmidtSq (ζ i)
  let v := (1-q)/3
  have hBulk := hq.2.trans_lt hqMax₁
  have hv₀ : 0≤v := by dsimp only [v]; linarith only [hBulk]
  have hv₁ : v≤1 := by dsimp only [v]; linarith only [hq.1]
  obtain ⟨hβ₀,hβ₁⟩ := hWeight q hq
  have hNorm₀ (i : J) : ‖β₀ • ξ (p i)‖≤B*r := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hβ₀ (hNorm _) (norm_nonneg _) hB₀.le
  have hNorm₁ (i : J) : ‖β₁ • ξ i‖≤B*r := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hβ₁ (hNorm _) (norm_nonneg _) hB₀.le
  have hSmall : B*r≤d := by simpa only [mul_comm] using (le_div_iff₀ hB₀).mp hrδ
  have hPoint (i : J) : |Z i-L i+K i/12|≤A*(B*r)^5 := by
    exact hBCH _ _ ((hξ _).smul (IsSelfAdjoint.all β₀)) ((hξ _).smul (IsSelfAdjoint.all β₁))
      (B*r) (hNorm₀ i) (hNorm₁ i) hSmall
  have hSum : |∑ i,(Z i-L i+K i/12)|≤(Fintype.card J:ℝ)*(A*(B*r)^5) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hPoint i).trans_eq (by simp [nsmul_eq_mul]))
  rw [sum_ginibreAngularLogQuadratic_eq_incrementSq_real p ξ hξ q hq.1 hBulk]
  change ‖((-v*(∑ i,L i):ℝ):ℂ)-(H:ℂ)‖≤_
  have hEq : (-v*(∑ i,L i))-H=v*(∑ i,(Z i-L i+K i/12)) := by
    change (-v*(∑ i,L i))-(-v*((∑ i,Z i)+(∑ i,K i)/12))=_
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div]
    ring
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,hEq,abs_mul,abs_of_nonneg hv₀]
  exact ((mul_le_of_le_one_left (abs_nonneg _) hv₁).trans hSum).trans_eq (by ring)

end NHBandPoisson
