module

public import NHBandPoisson.PoissonSwitchBridgeEnergyScaledSmallTailSeriesSlope
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Higher small-energy terms are exponentially negligible even
after differentiating the regularized distribution function. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 4600000 in
theorem exists_smallTailSlope_remainder_exponential_bound :
    let b := poissonSwitchBridgeEnergySmallTailSeriesParameter 0
    let β := b^2
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Ioc (0:ℝ) 1,
      |poissonSwitchBridgeEnergyScaledSmallTailRealSeriesSlope x-reciprocalGaussianGammaFactorSlope b x| ≤
        M*(2/x+3/(16*β))*Real.exp (-2*β/x) := by
  intro b₀ β
  let b := poissonSwitchBridgeEnergySmallTailSeriesParameter
  let c := reciprocalSqrtSeriesCoefficient
  let q := Real.exp (-2*β)
  let A (n : ℕ) := c (n+1)*q^(n+1)
  let Z := 1/(Real.sqrt Real.pi*Real.sqrt b₀)
  let D := poissonSwitchBridgeEnergyScaledSmallTailTermSlope
  have hβ : 0 < β := sq_pos_of_pos (poissonSwitchBridgeEnergySmallTailSeriesParameter_pos 0)
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hA : Summable A := (hasSum_reciprocalSqrtSeries hq hq').summable.comp_injective
    (fun i j h ↦ Nat.add_right_cancel h)
  have hA₀ (n : ℕ) : 0 ≤ A n := mul_nonneg (reciprocalSqrtSeriesCoefficient_pos _).le (pow_nonneg hq _)
  refine ⟨Z*(∑' n, A n),mul_nonneg hZ (tsum_nonneg hA₀),?_⟩
  intro x hx
  let E := Real.exp (-2*β/x)
  let z := 2/x+3/(16*β)
  have hz : 0 ≤ z := by unfold z; positivity [hx.1]
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hTerm (n : ℕ) : ‖D x (n+1)‖ ≤ (z*Z*E)*A n := by
    let d := (b (n+1))^2-β
    let e := Real.exp (-d/(4*x))
    have hn : 1 ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
    have hd : 8*β ≤ d :=
      ((le_mul_of_one_le_right (by positivity : 0 ≤ 8*β) hn)).trans
        (poissonSwitchBridgeEnergySeriesParameter_sq_sub_ge (n+1))
    have he₁ : e ≤ E := by
      change Real.exp (-d/(4*x)) ≤ Real.exp (-2*β/x)
      apply Real.exp_le_exp.mpr
      have he : 2*β/x = 8*β/(4*x) := by ring
      rw [show -2*β/x = -(2*β/x) by ring,he,neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_right hd (by positivity [hx.1]))
    have he₂ : e ≤ q^(n+1) := by
      have h := exp_poissonSwitchBridgeEnergySeriesParameter_sq_gap_le_geometric
        (x:=2*x) (R:=2) (by positivity [hx.1]) (by linarith [hx.2]) (n+1)
      change Real.exp (-d/(2*(2*x))) ≤ Real.exp (-4*β/2)^(n+1) at h
      have he : -4*β/2 = -2*β := by ring
      simpa only [q,e,he,show 2*(2*x) = 4*x by ring] using h
    have he : Real.exp (-d/(2*x)) ≤ E*q^(n+1) := by
      rw [show -d/(2*x) = -d/(4*x)+ -d/(4*x) by ring,Real.exp_add]
      exact mul_le_mul he₁ he₂ (Real.exp_pos _).le hE
    have hc : 0 ≤ c (n+1) := (reciprocalSqrtSeriesCoefficient_pos _).le
    calc
      _ ≤ z*Z*c (n+1)*Real.exp (-d/(2*x)) :=
        norm_poissonSwitchBridgeEnergyScaledSmallTailTermSlope_le hx.1 _
      _ ≤ z*Z*c (n+1)*(E*q^(n+1)) :=
        mul_le_mul_of_nonneg_left he (mul_nonneg (mul_nonneg hz hZ) hc)
      _ = _ := by unfold A; ring
  have hS : Summable (D x) := (summable_and_hasDerivAt_poissonSwitchBridgeEnergyScaledSmallTailRealSeries hx.1).1
  have hTail : Summable (fun n ↦ ‖D x (n+1)‖) :=
    (hA.mul_left (z*Z*E)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hTerm
  have he : (∑' n, D x n) = D x 0+∑' n, D x (n+1) := by
    simpa only [Finset.sum_range_one] using (hS.sum_add_tsum_nat_add 1).symm
  change |(∑' n, D x n)-reciprocalGaussianGammaFactorSlope b₀ x| ≤ (Z*(∑' n, A n))*z*E
  rw [he,show D x 0 = reciprocalGaussianGammaFactorSlope b₀ x from
    poissonSwitchBridgeEnergyScaledSmallTailTermSlope_zero x,add_sub_cancel_left,← Real.norm_eq_abs]
  calc
    _ ≤ ∑' n, ‖D x (n+1)‖ := norm_tsum_le_tsum_norm hTail
    _ ≤ ∑' n, (z*Z*E)*A n := hTail.tsum_le_tsum hTerm (hA.mul_left _)
    _ = _ := by rw [tsum_mul_left]; ring

set_option maxHeartbeats 4200000 in
theorem tendsto_div_pow_smallTailSlope_remainder (m : ℕ) :
    let b := poissonSwitchBridgeEnergySmallTailSeriesParameter 0
    Tendsto (fun x : ℝ ↦
      (poissonSwitchBridgeEnergyScaledSmallTailRealSeriesSlope x-reciprocalGaussianGammaFactorSlope b x)/x^m)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  intro b
  let β := b^2
  let δ := 3/(16*β)
  have hβ : 0 < β := sq_pos_of_pos (poissonSwitchBridgeEnergySmallTailSeriesParameter_pos 0)
  obtain ⟨M,_,hM⟩ := exists_smallTailSlope_remainder_exponential_bound
  have hX : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), x ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [show ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin,
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with x hx h1
    exact ⟨hx,h1.le⟩
  have hDecay (n : ℕ) : Tendsto (fun x : ℝ ↦ Real.exp (-2*β/x)/x^n) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) (2*β) (by positivity)).comp
      (tendsto_inv_nhdsGT_zero : Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[>] 0) atTop)
    refine h.congr fun x ↦ ?_
    change (x⁻¹)^(n:ℝ)*Real.exp (-(2*β)*x⁻¹) = _
    rw [Real.rpow_natCast,inv_pow,show -(2*β)*x⁻¹ = -2*β/x by ring,mul_comm]
    exact (div_eq_mul_inv _ _).symm
  have hFast : Tendsto (fun x : ℝ ↦ M*(2/x+δ)*Real.exp (-2*β/x)/x^m) (𝓝[>] 0) (𝓝 0) := by
    have h := (((hDecay (m+1)).const_mul 2).add ((hDecay m).const_mul δ)).const_mul M
    rw [mul_zero,mul_zero,zero_add,mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hX] with x hx
    rw [pow_succ]
    field_simp [hx.1.ne']
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hFast
  filter_upwards [hX] with x hx
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos hx.1 _)]
  exact div_le_div_of_nonneg_right (hM x hx) (pow_nonneg hx.1.le _)

end NHBandPoisson.PlanarPoissonSample
