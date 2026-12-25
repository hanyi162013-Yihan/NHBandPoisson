module

public import NHBandPoisson.PoissonSwitchBridgeEnergyQuadratureLimits

/-! The quadrature error for the reciprocal of a positive linear
function has an exact nonnegative squared-polynomial representation. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson.PlanarPoissonSample

local notation "A" => poissonSwitchBridgeEnergyQuadratureSlope
local notation "B" => poissonSwitchBridgeEnergyQuadratureConstant
local notation "P" => poissonSwitchBridgeEnergyQuadraturePolynomial
local notation "node" => poissonSwitchBridgeEnergyQuadratureNode
local notation "weight" => poissonSwitchBridgeEnergyQuadratureWeight

theorem poissonSwitchBridgeEnergyQuadratureSlope_pos (N : ℕ) : 0 < A N := by
  have he : node N false+node N true = A N := by
    let d := Real.sqrt ((A N)^2-4*B N)
    change (A N-d)/2+(A N+d)/2 = _
    ring
  rw [← he]
  exact add_pos (poissonSwitchBridgeEnergyQuadratureNode_pos N false)
    (poissonSwitchBridgeEnergyQuadratureNode_pos N true)

def poissonSwitchBridgeEnergyQuadratureResolventDenominator (N : ℕ) (b : ℝ) : ℝ :=
  1+b*A N+b^2*B N

theorem poissonSwitchBridgeEnergyQuadratureResolventDenominator_eq_mul (N : ℕ) (b : ℝ) :
    poissonSwitchBridgeEnergyQuadratureResolventDenominator N b =
      (1+b*node N false)*(1+b*node N true) := by
  let x := node N false
  let y := node N true
  let d := Real.sqrt ((A N)^2-4*B N)
  have h₁ : x+y = A N := by
    change (A N-d)/2+(A N+d)/2 = _
    ring
  obtain ⟨_,_,_,hFac⟩ := poissonSwitchBridgeEnergyQuadrature_nodes N
  have h₂ : x*y = B N := by
    have h := hFac 0
    change (0:ℝ)^2-A N*0+B N = (0-x)*(0-y) at h
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero,zero_add,zero_sub,neg_mul_neg]
      using h.symm
  change 1+b*A N+b^2*B N = (1+b*x)*(1+b*y)
  rw [← h₁,← h₂]
  ring

theorem poissonSwitchBridgeEnergyQuadratureResolventDenominator_pos (N : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    0 < poissonSwitchBridgeEnergyQuadratureResolventDenominator N b := by
  unfold poissonSwitchBridgeEnergyQuadratureResolventDenominator
  have := poissonSwitchBridgeEnergyQuadratureSlope_pos N
  have := poissonSwitchBridgeEnergyQuadratureConstant_pos N
  positivity

theorem poissonSwitchBridgeEnergyQuadratureResolventDenominator_mono (N : ℕ)
    {b b' : ℝ} (hb : 0 ≤ b) (h : b ≤ b') :
    poissonSwitchBridgeEnergyQuadratureResolventDenominator N b ≤
      poissonSwitchBridgeEnergyQuadratureResolventDenominator N b' := by
  unfold poissonSwitchBridgeEnergyQuadratureResolventDenominator
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right h (poissonSwitchBridgeEnergyQuadratureSlope_pos N).le))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb h 2) (poissonSwitchBridgeEnergyQuadratureConstant_pos N).le)

def poissonSwitchBridgeEnergyQuadratureResolventDefect (N : ℕ) (b : ℝ) : ℝ :=
  (∑' k : ℕ, (poissonSwitchBridgeSineVariance (N+k))^2/(1+b*poissonSwitchBridgeSineVariance (N+k))) -
    (weight N false/(1+b*node N false)+weight N true/(1+b*node N true))

theorem summable_poissonSwitchBridgeEnergy_quadrature_weighted_square (N : ℕ) :
    Summable (fun k : ℕ ↦ (poissonSwitchBridgeSineVariance (N+k))^2*
      (P N (poissonSwitchBridgeSineVariance (N+k)))^2) := by
  let x (k : ℕ) := poissonSwitchBridgeSineVariance (N+k)
  let f (t : ℝ) := -(B N)^2+(2*A N*B N)*t+(-((A N)^2+2*B N))*t^2+(2*A N)*t^3
  have hf : Summable (fun k ↦ (x k)^2*f (x k)) :=
    (summable_and_tsum_poissonSwitchBridgeSine_weighted_cubic N _ _ _ _).1
  have h₆ : Summable (fun k ↦ (x k)^6) :=
    summable_poissonSwitchBridgeSineVariance_pow_tail (q:=6) (by decide) N
  refine (h₆.sub hf).congr fun k ↦ ?_
  change (x k)^6-(x k)^2*f (x k) = (x k)^2*((x k)^2-A N*x k+B N)^2
  unfold f
  ring

set_option maxHeartbeats 3200000 in
theorem poissonSwitchBridgeEnergyQuadratureResolventDefect_eq (N : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    let d := poissonSwitchBridgeEnergyQuadratureResolventDenominator N b
    poissonSwitchBridgeEnergyQuadratureResolventDefect N b =
      (b^4/d^2)*∑' k : ℕ, (poissonSwitchBridgeSineVariance (N+k))^2*
        (P N (poissonSwitchBridgeSineVariance (N+k)))^2/(1+b*poissonSwitchBridgeSineVariance (N+k)) := by
  intro d
  let x (k : ℕ) := poissonSwitchBridgeSineVariance (N+k)
  let h := 1+b*A N
  let a₀ := h*(d+b^2*B N)/d^2
  let a₁ := (-h*b^2*A N-b*(d+b^2*B N))/d^2
  let a₂ := (h*b^2+b^3*A N)/d^2
  let a₃ := -b^3/d^2
  let q (t : ℝ) := a₀+a₁*t+a₂*t^2+a₃*t^3
  have hd : 0 < d := poissonSwitchBridgeEnergyQuadratureResolventDenominator_pos N hb
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 < 1+b*t :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hb ht)
  have hq (t : ℝ) : (1+b*t)*q t = 1-(b^4/d^2)*(P N t)^2 := by
    have he : q t = (h-b*t)*(d+b^2*P N t)/d^2 := by
      unfold q a₀ a₁ a₂ a₃ poissonSwitchBridgeEnergyQuadraturePolynomial
      ring
    rw [he]
    field_simp [hd.ne']
    unfold d h poissonSwitchBridgeEnergyQuadratureResolventDenominator poissonSwitchBridgeEnergyQuadraturePolynomial
    ring
  obtain ⟨_,_,_,hFac⟩ := poissonSwitchBridgeEnergyQuadrature_nodes N
  have hZero (i : Bool) : P N (node N i) = 0 := by
    cases i
    · rw [hFac,sub_self,zero_mul]
    · rw [hFac,sub_self,mul_zero]
  have hEval (i : Bool) : q (node N i) = 1/(1+b*node N i) := by
    have he := hq (node N i)
    rw [hZero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero] at he
    apply (eq_div_iff (hp _ (poissonSwitchBridgeEnergyQuadratureNode_pos N i).le).ne').mpr
    rw [mul_comm]
    linarith
  have hPoint (t : ℝ) (ht : 0 ≤ t) :
      t^2/(1+b*t)-t^2*q t = (b^4/d^2)*(t^2*(P N t)^2/(1+b*t)) := by
    calc
      _ = t^2*(1-(1+b*t)*q t)/(1+b*t) := by field_simp [(hp t ht).ne']
      _ = _ := by rw [hq]; ring
  have hx (k : ℕ) : 0 < x k := poissonSwitchBridgeSineVariance_pos (N+k)
  have hDen (k : ℕ) : 1 ≤ 1+b*x k := le_add_of_nonneg_right (mul_nonneg hb (hx k).le)
  have hI : Summable (fun k ↦ (x k)^2/(1+b*x k)) :=
    (summable_poissonSwitchBridgeSineVariance_pow_tail (q:=2) (by decide) N).of_nonneg_of_le
      (fun k ↦ div_nonneg (sq_nonneg _) (hp _ (hx k).le).le)
      (fun k ↦ div_le_self (sq_nonneg _) (hDen k))
  obtain ⟨hC,hSum⟩ := summable_and_tsum_poissonSwitchBridgeSine_weighted_cubic N a₀ a₁ a₂ a₃
  have hQ := poissonSwitchBridgeEnergyQuadrature_exact_cubic N a₀ a₁ a₂ a₃
  change weight N false*q (node N false)+weight N true*q (node N true) = _ at hQ
  rw [hEval,hEval,mul_one_div,mul_one_div] at hQ
  change (∑' k, (x k)^2*q (x k)) = _ at hSum
  simp only [poissonSwitchBridgeEnergyQuadratureResolventDefect]
  rw [hQ,hSum.symm,← hI.tsum_sub hC]
  change (∑' k, ((x k)^2/(1+b*x k)-(x k)^2*q (x k))) = _
  simp_rw [fun k ↦ hPoint (x k) (hx k).le,tsum_mul_left]
  rfl

theorem poissonSwitchBridgeEnergyQuadratureResolventDefect_bounds
    (N : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    let d := poissonSwitchBridgeEnergyQuadratureResolventDenominator N b
    let E := poissonSwitchBridgeEnergyQuadratureSixthDefect N
    (b^4/d^2)*(E/(1+b*poissonSwitchBridgeSineVariance N)) ≤
      poissonSwitchBridgeEnergyQuadratureResolventDefect N b ∧
    poissonSwitchBridgeEnergyQuadratureResolventDefect N b ≤ (b^4/d^2)*E := by
  intro d E
  let x (k : ℕ) := poissonSwitchBridgeSineVariance (N+k)
  let W (k : ℕ) := (x k)^2*(P N (x k))^2
  let h (k : ℕ) := 1+b*x k
  have hx (k : ℕ) : 0 < x k := poissonSwitchBridgeSineVariance_pos _
  have hh (k : ℕ) : 1 ≤ h k := le_add_of_nonneg_right (mul_nonneg hb (hx k).le)
  have hW (k : ℕ) : 0 ≤ W k := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hS : Summable W := summable_poissonSwitchBridgeEnergy_quadrature_weighted_square N
  have hU (k : ℕ) : W k/h k ≤ W k := div_le_self (hW k) (hh k)
  have hI : Summable (fun k ↦ W k/h k) :=
    hS.of_nonneg_of_le (fun k ↦ div_nonneg (hW k) ((zero_le_one : (0:ℝ) ≤ 1).trans (hh k))) hU
  have hTop (k : ℕ) : h k ≤ h 0 := by
    unfold h
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ hb
    exact strictAnti_poissonSwitchBridgeSineVariance.antitone (by omega : N+0 ≤ N+k)
  have hL (k : ℕ) : W k/h 0 ≤ W k/h k :=
    div_le_div_of_nonneg_left (hW k) (zero_lt_one.trans_le (hh k)) (hTop k)
  have hI' : Summable (fun k ↦ W k/h 0) := hS.div_const _
  have hE : E = ∑' k, W k := poissonSwitchBridgeEnergyQuadratureSixthDefect_eq_tsum N
  rw [poissonSwitchBridgeEnergyQuadratureResolventDefect_eq N hb,hE]
  change (b^4/d^2)*((∑' k, W k)/h 0) ≤ (b^4/d^2)*(∑' k, W k/h k) ∧
    (b^4/d^2)*(∑' k, W k/h k) ≤ (b^4/d^2)*(∑' k, W k)
  rw [← tsum_div_const]
  exact ⟨mul_le_mul_of_nonneg_left (hI'.tsum_le_tsum hL hI) (by positivity),
    mul_le_mul_of_nonneg_left (hI.tsum_le_tsum hU hS) (by positivity)⟩

theorem poissonSwitchBridgeEnergyQuadratureSixthDefect_pos (N : ℕ) :
    0 < poissonSwitchBridgeEnergyQuadratureSixthDefect N := by
  let x (k : ℕ) := poissonSwitchBridgeSineVariance (N+k)
  let W (k : ℕ) := (x k)^2*(P N (x k))^2
  obtain ⟨_,_,_,hFac⟩ := poissonSwitchBridgeEnergyQuadrature_nodes N
  have h01 : x 1 < x 0 := strictAnti_poissonSwitchBridgeSineVariance (by omega : N+0 < N+1)
  have h12 : x 2 < x 1 := strictAnti_poissonSwitchBridgeSineVariance (by omega : N+1 < N+2)
  have hSome : ∃ k : ℕ, P N (x k) ≠ 0 := by
    by_contra! h
    have hRoot (k : ℕ) : x k = node N false ∨ x k = node N true := by
      have h0 := h k
      rw [hFac,mul_eq_zero,sub_eq_zero,sub_eq_zero] at h0
      exact h0
    rcases hRoot 0 with h₀ | h₀ <;> rcases hRoot 1 with h₁ | h₁ <;>
      rcases hRoot 2 with h₂ | h₂ <;> linarith
  obtain ⟨k,hk⟩ := hSome
  have hW₀ : 0 < W k := mul_pos (sq_pos_of_pos (poissonSwitchBridgeSineVariance_pos (N+k)))
    (sq_pos_of_ne_zero hk)
  have hS : Summable W := summable_poissonSwitchBridgeEnergy_quadrature_weighted_square N
  rw [poissonSwitchBridgeEnergyQuadratureSixthDefect_eq_tsum]
  exact hW₀.trans_le (by
    simpa only [Finset.sum_singleton] using hS.sum_le_tsum {k}
      (fun i _ ↦ mul_nonneg (sq_nonneg (x i)) (sq_nonneg (P N (x i)))))

end NHBandPoisson.PlanarPoissonSample
