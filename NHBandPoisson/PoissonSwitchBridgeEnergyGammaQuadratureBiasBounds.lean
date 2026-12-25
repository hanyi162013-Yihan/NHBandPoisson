module

public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadratureRate
public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadratureLogBias

/-! The positive resolvent error is uniformly close to its leading
power on any fixed bounded range of transform arguments. -/

@[expose] public noncomputable section

open MeasureTheory Polynomial Set
open scoped Interval

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeEnergyGammaQuadratureBiasBound (N d : ℕ) (b : ℝ) : ℝ :=
  let v := poissonSwitchBridgeSineVariance N
  (1+2*b*v)^(2*d)*(1+b*v)

theorem poissonSwitchBridgeEnergyGammaQuadratureDefect_eq_tsum
    (N : ℕ) {d : ℕ} (hd : 0 < d) :
    let Q := poissonSwitchBridgeEnergyGammaQuadrature N hd
    let x k := poissonSwitchBridgeTailSineVariance N k
    poissonSwitchBridgeEnergyGammaQuadratureDefect N hd =
      ∑' k : ℕ, (x k)^2*(Q.nodal.eval (x k))^2 := by
  intro Q x
  change (∑' k : ℕ, (x k)^2*(Q.nodal*Q.nodal).eval (x k)) = _
  simp_rw [eval_mul,← pow_two]

set_option maxHeartbeats 3500000 in
theorem poissonSwitchBridgeEnergyGammaQuadratureResolventDefect_bounds
    (N : ℕ) {d : ℕ} (hd : 0 < d) {b B : ℝ} (hb : 0 ≤ b) (hB : b ≤ B) :
    let E := poissonSwitchBridgeEnergyGammaQuadratureDefect N hd
    let M := poissonSwitchBridgeEnergyGammaQuadratureBiasBound N d B
    b^(2*d)*E/M ≤ poissonSwitchBridgeEnergyGammaQuadratureResolventDefect N hd b ∧
      poissonSwitchBridgeEnergyGammaQuadratureResolventDefect N hd b ≤ b^(2*d)*E := by
  intro E M
  let Q := poissonSwitchBridgeEnergyGammaQuadrature N hd
  let v := poissonSwitchBridgeSineVariance N
  let x := poissonSwitchBridgeTailSineVariance N
  let D := ∏ t ∈ Q.nodes, (1+b*t)
  let W (k : ℕ) := (x k)^2*(Q.nodal.eval (x k))^2
  let P (k : ℕ) := 1+b*x k
  let V := 1+B*v
  let U := 1+2*B*v
  have hB₀ : 0 ≤ B := hb.trans hB
  have hv : 0 < v := poissonSwitchBridgeSineVariance_pos N
  have hx (k : ℕ) : 0 < x k := (poissonSwitchBridgeTailSineVariance_interior N k).1
  have hD₁ : 1 ≤ D := Finset.one_le_prod₀ fun t ht ↦
    le_add_of_nonneg_right (mul_nonneg hb (Q.nodes_mem t ht).1.le)
  have hD₀ : 0 < D := zero_lt_one.trans_le hD₁
  have hU : 0 < U := by unfold U; positivity
  have hV : 0 < V := by unfold V; positivity
  have hD₂ : D ≤ U^d := by
    unfold D
    have hProd : (∏ _ ∈ Q.nodes, U) = U^d := by rw [Finset.prod_const,Q.nodes_card]
    rw [← hProd]
    apply Finset.prod_le_prod₀
    · exact fun t ht ↦ add_nonneg zero_le_one (mul_nonneg hb (Q.nodes_mem t ht).1.le)
    · intro t ht
      unfold U
      apply add_le_add le_rfl
      have h := Q.nodes_mem t ht
      exact (mul_le_mul hB h.2.le h.1.le hB₀).trans_eq (by ring)
  have hD₃ : D^2 ≤ U^(2*d) := by
    have h := pow_le_pow_left₀ hD₀.le hD₂ 2
    simpa only [← pow_mul,mul_comm d 2] using h
  have hE : 0 ≤ E := (poissonSwitchBridgeEnergyGammaQuadratureDefect_pos N hd).le
  have hM : 0 < M := by
    change 0 < U^(2*d)*V
    positivity
  have hWE : E = ∑' k, W k := poissonSwitchBridgeEnergyGammaQuadratureDefect_eq_tsum N hd
  have hW (k : ℕ) : 0 ≤ W k := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hWS : Summable W := by
    have h := summable_weighted_polynomial_eval
      (fun k ↦ ⟨(poissonSwitchBridgeTailSineVariance_interior N k).1.le,
        (poissonSwitchBridgeTailSineVariance_interior N k).2.le⟩)
      (summable_poissonSwitchBridgeTailSineVariance_sq N) (Q.nodal*Q.nodal)
    simpa only [W,eval_mul,pow_two] using h
  have hP₁ (k : ℕ) : 1 ≤ P k := le_add_of_nonneg_right (mul_nonneg hb (hx k).le)
  have hP₀ (k : ℕ) : 0 < P k := zero_lt_one.trans_le (hP₁ k)
  have hTop (k : ℕ) : P k ≤ V := by
    unfold P V
    apply add_le_add le_rfl
    exact mul_le_mul hB (strictAnti_poissonSwitchBridgeSineVariance.antitone
      (Nat.le_add_right N k)) (hx k).le hB₀
  have hI : Summable (fun k ↦ W k/P k) :=
    hWS.of_nonneg_of_le (fun k ↦ div_nonneg (hW k) (hP₀ k).le) (fun k ↦ div_le_self (hW k) (hP₁ k))
  have hSum : E/V ≤ (∑' k, W k/P k) ∧ (∑' k, W k/P k) ≤ E := by
    rw [hWE,← tsum_div_const]
    exact ⟨(hWS.div_const V).tsum_le_tsum (fun k ↦ div_le_div_of_nonneg_left (hW k) (hP₀ k) (hTop k)) hI,
      hI.tsum_le_tsum (fun k ↦ div_le_self (hW k) (hP₁ k)) hWS⟩
  rw [poissonSwitchBridgeEnergyGammaQuadratureResolventDefect_eq N hd hb]
  change b^(2*d)*E/M ≤ b^(2*d)/D^2*(∑' k, W k/P k) ∧
    b^(2*d)/D^2*(∑' k, W k/P k) ≤ b^(2*d)*E
  constructor
  · calc
      _ = b^(2*d)/U^(2*d)*(E/V) := by
        change b^(2*d)*E/(U^(2*d)*V) = _
        rw [div_mul_div_comm]
      _ ≤ b^(2*d)/D^2*(E/V) := by
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity) hD₃)
          (div_nonneg hE hV.le)
      _ ≤ _ := mul_le_mul_of_nonneg_left hSum.1 (by positivity)
  · calc
      _ ≤ b^(2*d)/D^2*E := mul_le_mul_of_nonneg_left hSum.2 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_self (by positivity) (one_le_pow₀ hD₁)) hE

def poissonSwitchBridgeEnergyGammaQuadratureLaplaceCoefficient (d : ℕ) (u : ℝ) : ℝ :=
  (2:ℝ)^(2*d+1)*u^(2*d+2)/((2*d+2:ℕ):ℝ)

set_option maxHeartbeats 4000000 in
theorem poissonSwitchBridgeEnergyGammaQuadratureLogBias_bounds
    (N : ℕ) {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : 0 ≤ u) :
    let E := poissonSwitchBridgeEnergyGammaQuadratureDefect N hd
    let K := poissonSwitchBridgeEnergyGammaQuadratureLaplaceCoefficient d u
    let M := poissonSwitchBridgeEnergyGammaQuadratureBiasBound N d (2*u)
    K*E/M ≤ Real.log (poissonSwitchBridgeEnergyLaplace u)-
      Real.log (poissonSwitchBridgeEnergyGammaQuadratureLaplace u N hd) ∧
    Real.log (poissonSwitchBridgeEnergyLaplace u)-
      Real.log (poissonSwitchBridgeEnergyGammaQuadratureLaplace u N hd) ≤ K*E := by
  intro E K M
  let k := 2*d+1
  let F (t : ℝ) := 2*t*poissonSwitchBridgeEnergyGammaQuadratureResolventDefect N hd (2*t)
  let U (t : ℝ) := ((2:ℝ)^k*E)*t^k
  let L (t : ℝ) := ((2:ℝ)^k*E/M)*t^k
  have hPoint (t : ℝ) (ht : t ∈ Icc (0:ℝ) u) : L t ≤ F t ∧ F t ≤ U t := by
    have h₀ : 0 ≤ 2*t := by positivity [ht.1]
    have hB := poissonSwitchBridgeEnergyGammaQuadratureResolventDefect_bounds N hd h₀
      (mul_le_mul_of_nonneg_left ht.2 (by norm_num : (0:ℝ) ≤ 2))
    have he : (2*t)*((2*t)^(2*d)*E) = U t := by
      unfold U k
      rw [← mul_assoc,← pow_succ',mul_pow]
      ring
    have hL : (2*t)*((2*t)^(2*d)*E/M) = L t := by
      rw [← mul_div_assoc,he]
      unfold U L
      ring
    exact ⟨hL ▸ mul_le_mul_of_nonneg_left hB.1 h₀,he ▸ mul_le_mul_of_nonneg_left hB.2 h₀⟩
  obtain ⟨hFI,hFE⟩ := intervalIntegrable_and_integral_gammaQuadrature_log_bias N hd hu
  change (∫ t in 0..u, F t) = _ at hFE
  have hLI : IntervalIntegrable L volume 0 u := (show Continuous L by unfold L; fun_prop).intervalIntegrable _ _
  have hUI : IntervalIntegrable U volume 0 u := (show Continuous U by unfold U; fun_prop).intervalIntegrable _ _
  have hLE : (∫ t in 0..u, L t) = K*E/M := by
    unfold L K poissonSwitchBridgeEnergyGammaQuadratureLaplaceCoefficient k
    rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (by omega : (2*d+1+1:ℕ) ≠ 0),sub_zero]
    have hk : (2*d+1+1:ℕ) = 2*d+2 := by omega
    rw [hk]
    push_cast
    ring
  have hUE : (∫ t in 0..u, U t) = K*E := by
    unfold U K poissonSwitchBridgeEnergyGammaQuadratureLaplaceCoefficient k
    rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (by omega : (2*d+1+1:ℕ) ≠ 0),sub_zero]
    have hk : (2*d+1+1:ℕ) = 2*d+2 := by omega
    rw [hk]
    push_cast
    ring
  rw [← hFE,← hLE,← hUE]
  exact ⟨intervalIntegral.integral_mono_on hu hLI hFI fun t ht ↦ (hPoint t ht).1,
    intervalIntegral.integral_mono_on hu hFI hUI fun t ht ↦ (hPoint t ht).2⟩

end NHBandPoisson.PlanarPoissonSample
