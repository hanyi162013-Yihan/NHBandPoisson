module

public import NHBandPoisson.PoissonSwitchBridgeAlternatingHitLaw

/-! The alternating crossing probabilities determine the two-sided
crossing probability by a telescoping inclusion-exclusion identity. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeCenteredAlternationWeight (a c : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(bridgeAlternatingEndpointCenter c a (n+1))^2/(2*poissonSwitchVarianceRate))

theorem summable_poissonSwitchBridgeCenteredAlternationWeight {a c : ℝ} (hC : |c| < a) :
    Summable (poissonSwitchBridgeCenteredAlternationWeight a c) := by
  have ha := (abs_nonneg c).trans_lt hC
  let v := poissonSwitchVarianceRate
  have hv : 0 < v := poissonSwitchVarianceRate_pos
  let k := -(2*a^2)/v
  have hk : k < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hv
  have h := Real.summable_exp_nat_mul_of_ge (f:=fun n ↦ (n:ℝ)^2) hk (by
    intro n
    simpa only [pow_two] using (show (n:ℝ) ≤ (n:ℝ)*(n:ℝ) by exact_mod_cast Nat.le_mul_self n))
  refine h.of_nonneg_of_le (fun n ↦ Real.exp_nonneg _) fun n ↦ ?_
  have hOsc : |(-1:ℝ)^(n+1)*(-c)| = |c| := by
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_neg]
  have hE : 2*(n:ℝ)*a ≤ bridgeAlternatingEndpointCenter c a (n+1) := by
    have hl : -|c| ≤ (-1:ℝ)^(n+1)*(-c) := by
      rw [← hOsc]
      exact neg_abs_le _
    unfold bridgeAlternatingEndpointCenter
    push_cast
    linarith [neg_abs_le c]
  have hN : 0 ≤ 2*(n:ℝ)*a := by positivity
  have hS : (2*(n:ℝ)*a)^2 ≤ (bridgeAlternatingEndpointCenter c a (n+1))^2 :=
    (sq_le_sq₀ hN (hN.trans hE)).mpr hE
  unfold poissonSwitchBridgeCenteredAlternationWeight
  apply Real.exp_monotone
  change -_/(2*v) ≤ k*_
  rw [show k*(n:ℝ)^2 = -(2*(n:ℝ)*a)^2/(2*v) by
    unfold k
    field_simp [hv.ne']]
  exact div_le_div_of_nonneg_right (neg_le_neg hS) (by positivity)

private theorem tsum_alternating_of_add_succ {p q : ℕ → ℝ}
    (hp : ∀ n, 0 ≤ p n) (hRec : ∀ n, p n+p (n+1) = q n) (hQ : Summable q) :
    p 0 = ∑' n : ℕ, (-1:ℝ)^n*q n := by
  have hpLim : Tendsto p atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hQ.tendsto_atTop_zero hp
      (fun n ↦ by linarith [hRec n,hp (n+1)])
  have hErr (n : ℕ) : |(-1:ℝ)^n*p n| = p n := by
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (hp n)]
  have hpErr : Tendsto (fun n ↦ (-1:ℝ)^n*p n) atTop (𝓝 0) := by
    have hh : Tendsto (fun n ↦ |(-1:ℝ)^n*p n|) atTop (𝓝 0) := hpLim.congr fun n ↦ (hErr n).symm
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hh)
  have hSum (k : ℕ) :
      (∑ i ∈ Finset.range k, (-1:ℝ)^i*q i) = p 0-(-1:ℝ)^k*p k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,ih,pow_succ]
      have h := congrArg (fun x : ℝ ↦ (-1:ℝ)^k*x) (hRec k)
      change (-1:ℝ)^k*(p k+p (k+1)) = (-1:ℝ)^k*q k at h
      linear_combination -h
  have hS := hQ.alternating.hasSum.tendsto_sum_nat
  have hT : Tendsto (fun k ↦ ∑ i ∈ Finset.range k, (-1:ℝ)^i*q i) atTop (𝓝 (p 0)) := by
    have h := (tendsto_const_nhds (x:=p 0)).sub hpErr
    rw [sub_zero] at h
    exact h.congr fun k ↦ (hSum k).symm
  exact tendsto_nhds_unique hT hS

theorem measureReal_poissonSwitchBrownianBridgePathLaw_either_first_hit_center
    {a c : ℝ} (hC : |c| < a) :
    (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).real
      (unitIntervalAlternatingHitSet a c 1 true ∪ unitIntervalAlternatingHitSet a c 1 false) =
      ∑' n : ℕ, (-1:ℝ)^n*(poissonSwitchBridgeCenteredAlternationWeight a c n+
        poissonSwitchBridgeCenteredAlternationWeight a (-c) n) := by
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let A (n : ℕ) := unitIntervalAlternatingHitSet a c (n+1) true
  let B (n : ℕ) := unitIntervalAlternatingHitSet a c (n+1) false
  let p (n : ℕ) := μ.real (A n ∪ B n)
  let q (n : ℕ) := poissonSwitchBridgeCenteredAlternationWeight a c n+
    poissonSwitchBridgeCenteredAlternationWeight a (-c) n
  have hRec (n : ℕ) : p n+p (n+1) = q n := by
    have hM : MeasurableSet (B n) := (isClosed_unitIntervalAlternatingHitSet _ _ _ _).measurableSet
    have h := measureReal_union_add_inter (μ:=μ) (s:=A n) hM
    have hAB : A n ∩ B n = A (n+1) ∪ B (n+1) :=
      unitIntervalAlternatingHitSet_inter_eq_union_succ a c n
    rw [hAB] at h
    have hUp : μ.real (A n) = poissonSwitchBridgeCenteredAlternationWeight a c n :=
      measureReal_poissonSwitchBrownianBridgePathLaw_alternating_hits_up_center hC (n+1)
    have hDown : μ.real (B n) = poissonSwitchBridgeCenteredAlternationWeight a (-c) n :=
      measureReal_poissonSwitchBrownianBridgePathLaw_alternating_hits_down_center hC (n+1)
    rwa [hUp,hDown] at h
  have hQ : Summable q := (summable_poissonSwitchBridgeCenteredAlternationWeight hC).add
    (summable_poissonSwitchBridgeCenteredAlternationWeight (by simpa only [abs_neg] using hC))
  exact tsum_alternating_of_add_succ (p:=p) (q:=q) (fun _ ↦ measureReal_nonneg) hRec hQ

def poissonSwitchBridgeAlternationWeight (a : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(2*(((n+1:ℕ):ℝ)*a)^2)/poissonSwitchVarianceRate)

theorem poissonSwitchBridgeCenteredAlternationWeight_zero_center (a : ℝ) (n : ℕ) :
    poissonSwitchBridgeCenteredAlternationWeight a 0 n = poissonSwitchBridgeAlternationWeight a n := by
  simp only [poissonSwitchBridgeCenteredAlternationWeight,bridgeAlternatingEndpointCenter,neg_zero,mul_zero,
    zero_add,add_zero,poissonSwitchBridgeAlternationWeight]
  congr 1
  field_simp [poissonSwitchVarianceRate_pos.ne']

theorem summable_poissonSwitchBridgeAlternationWeight {a : ℝ} (ha : 0 < a) :
    Summable (poissonSwitchBridgeAlternationWeight a) :=
  (summable_poissonSwitchBridgeCenteredAlternationWeight (c:=0) (by simpa only [abs_zero] using ha)).congr
    (poissonSwitchBridgeCenteredAlternationWeight_zero_center a)

theorem summable_poissonSwitchBridgeAlternatingSeries {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ ↦ (-1:ℝ)^n*poissonSwitchBridgeAlternationWeight a n) :=
  (summable_poissonSwitchBridgeAlternationWeight ha).alternating

theorem measureReal_poissonSwitchBrownianBridgePathLaw_either_first_hit
    {a : ℝ} (ha : 0 < a) :
    (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).real
      (unitIntervalAlternatingHitSet a 0 1 true ∪ unitIntervalAlternatingHitSet a 0 1 false) =
      2*(∑' n : ℕ, (-1:ℝ)^n*poissonSwitchBridgeAlternationWeight a n) := by
  rw [measureReal_poissonSwitchBrownianBridgePathLaw_either_first_hit_center
    (by simpa only [abs_zero] using ha)]
  simp only [neg_zero,poissonSwitchBridgeCenteredAlternationWeight_zero_center]
  rw [← tsum_mul_left]
  congr 1
  funext n
  ring

end NHBandPoisson.PlanarPoissonSample
