module

public import NHBandPoisson.UnitExponentialMoments
public import NHBandPoisson.FiniteBoundedAverages
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Exponential samples have polynomially small exceptional
probabilities for fixed tolerances in their power averages. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

def unitExpSample (W : ℕ) : Measure (Fin W → ℝ) :=
  Measure.pi fun _ ↦ expMeasure 1

instance (W : ℕ) : IsProbabilityMeasure (unitExpSample W) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin W ↦ expMeasure 1))

def powerAverage {W : ℕ} (k : ℕ) (x : Fin W → ℝ) : ℝ :=
  (∑ i : Fin W, (x i) ^ k) / W

theorem measurable_powerAverage (W k : ℕ) : Measurable (powerAverage (W := W) k) := by
  unfold powerAverage
  exact (Finset.measurable_sum (Finset.univ : Finset (Fin W))
    (fun i _ ↦ (measurable_pi_apply i).pow_const k)).div_const (W : ℝ)

def clippedPower (B : ℝ) (k : ℕ) (x : ℝ) : ℝ := (min (max x 0) B) ^ k

theorem measurable_clippedPower (B : ℝ) (k : ℕ) : Measurable (clippedPower B k) :=
  ((measurable_id.max measurable_const).min measurable_const).pow_const k

theorem clippedPower_eq {B x : ℝ} (k : ℕ) (hx : 0 ≤ x) (hB : x ≤ B) :
    clippedPower B k x = x ^ k := by
  rw [clippedPower, max_eq_left hx, min_eq_left hB]

theorem tendsto_integral_clippedPower (k : ℕ) (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n)
    (hGrow : Tendsto B atTop atTop) :
    Tendsto (fun n ↦ ∫ x, clippedPower (B n) k x ∂expMeasure 1) atTop (𝓝 (k.factorial : ℝ)) := by
  rw [← integral_unitExp_pow k]
  apply tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ x ^ k)
  · exact Eventually.of_forall fun n ↦ (measurable_clippedPower _ _).aestronglyMeasurable
  · refine Eventually.of_forall fun n ↦ ae_unitExp_nonneg.mono fun x hx ↦ ?_
    have hMin : 0 ≤ min (max x 0) (B n) := le_min (le_max_right _ _) (hB n)
    rw [clippedPower, Real.norm_of_nonneg (pow_nonneg hMin _), max_eq_left hx]
    exact pow_le_pow_left₀ (le_min hx (hB n)) (min_le_left _ _) _
  · exact integrable_unitExp_pow k
  · refine ae_unitExp_nonneg.mono fun x hx ↦ ?_
    have hEq : (fun n ↦ x ^ k) =ᶠ[atTop] fun n ↦ clippedPower (B n) k x :=
      (hGrow.eventually_ge_atTop x).mono fun n hn ↦ (clippedPower_eq k hx hn).symm
    exact tendsto_const_nhds.congr' hEq

theorem measureReal_unitExpSample_powerAverage_abs_ge_le {W k : ℕ} (hW : 0 < W)
    {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε)
    (hBias : |(∫ x, clippedPower B k x ∂expMeasure 1) - (k.factorial : ℝ)| ≤ ε / 2) :
    (unitExpSample W).real {x | ε ≤ |powerAverage k x - (k.factorial : ℝ)|} ≤
      (W : ℝ) * Real.exp (-B) + 2 * Real.exp (-2 * (W : ℝ) * (ε / 2) ^ 2 / (B ^ k) ^ 2) := by
  let μ := unitExpSample W
  let m := ∫ x, clippedPower B k x ∂expMeasure 1
  let X (i : Fin W) (x : Fin W → ℝ) := clippedPower B k (x i)
  let K : ℝ≥0 := (B ^ k).toNNReal
  have hK : (K : ℝ) = B ^ k := Real.coe_toNNReal _ (pow_nonneg hB.le _)
  have hK' : 0 < K := by exact_mod_cast hK.symm ▸ pow_pos hB k
  have hW' : 0 < (W : ℝ) := by exact_mod_cast hW
  letI : Nonempty (Fin W) := ⟨⟨0, hW⟩⟩
  have hX (i : Fin W) : Measurable (X i) := (measurable_clippedPower _ _).comp (measurable_pi_apply i)
  have hIn (i : Fin W) (x : Fin W → ℝ) : X i x ∈ Icc 0 (K : ℝ) := by
    have hMin := le_min (le_max_right (x i) 0) hB.le
    exact ⟨pow_nonneg hMin _, hK.symm ▸ pow_le_pow_left₀ hMin (min_le_right _ _) _⟩
  have hInd : iIndepFun X μ :=
    iIndepFun_pi (fun _ ↦ (measurable_clippedPower B k).aemeasurable)
  have hEval (i : Fin W) : MeasurePreserving (fun x : Fin W → ℝ ↦ x i) μ (expMeasure 1) :=
    measurePreserving_eval (fun _ : Fin W ↦ expMeasure 1) i
  have hM (i : Fin W) : (∫ x, X i x ∂μ) = m := by
    calc
      _ = ∫ x, clippedPower B k x ∂μ.map (fun x : Fin W → ℝ ↦ x i) :=
        (integral_map (hEval i).measurable.aemeasurable (measurable_clippedPower B k).aestronglyMeasurable).symm
      _ = _ := by rw [(hEval i).map_eq]
  let E := ⋃ i : Fin W, {x : Fin W → ℝ | B < x i}
  let F := {x : Fin W → ℝ | ε / 2 ≤ |(∑ i, (X i x - m)) / W|}
  have hTail : μ.real E ≤ (W : ℝ) * Real.exp (-B) := by
    apply (measureReal_iUnion_fintype_le (fun i : Fin W ↦ {x : Fin W → ℝ | B < x i})).trans_eq
    have hTerm (i : Fin W) : μ.real {x : Fin W → ℝ | B < x i} = Real.exp (-B) := by
      change μ.real ((fun x : Fin W → ℝ ↦ x i) ⁻¹' Ioi B) = _
      rw [measureReal_def, ← Measure.map_apply (hEval i).measurable measurableSet_Ioi, (hEval i).map_eq,
        ← measureReal_def, real_unitExp_Ioi hB.le]
    simp_rw [hTerm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hClipped := measureReal_finiteAverage_abs_ge_le μ X hX hK' hIn hInd (half_pos hε)
  simp_rw [hM, Fintype.card_fin, hK] at hClipped
  have hNonneg : ∀ᵐ x ∂μ, ∀ i, 0 ≤ x i :=
    ae_all_iff.mpr fun i ↦ (hEval i).quasiMeasurePreserving.ae ae_unitExp_nonneg
  have hCover : ∀ᵐ x ∂μ, (ε ≤ |powerAverage k x - (k.factorial : ℝ)|) → x ∈ E ∪ F := by
    filter_upwards [hNonneg] with x hx
    intro hBad
    by_cases hE : x ∈ E
    · exact Or.inl hE
    right
    have hAll (i : Fin W) : x i ≤ B := le_of_not_gt fun hi ↦ hE (mem_iUnion.mpr ⟨i, hi⟩)
    have hEq (i : Fin W) : X i x = (x i) ^ k := clippedPower_eq k (hx i) (hAll i)
    have hA : (∑ i, (X i x - m)) / W = powerAverage k x - m := by
      simp_rw [hEq]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        sub_div, mul_div_cancel_left₀ _ hW'.ne']
      rfl
    change ε / 2 ≤ |(∑ i, (X i x - m)) / W|
    rw [hA]
    linarith [abs_sub_le (powerAverage k x) m (k.factorial : ℝ)]
  have hMeasure : μ.real {x | ε ≤ |powerAverage k x - (k.factorial : ℝ)|} ≤ μ.real (E ∪ F) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hCover)
  exact hMeasure.trans ((measureReal_union_le E F).trans (add_le_add hTail hClipped))


theorem tendsto_nat_rpow_mul_exp_neg_rpow (D r c : ℝ) (hr : 0 < r) (hc : 0 < c) :
    Tendsto (fun W : ℕ ↦ (W : ℝ) ^ D * Real.exp (-(c * (W : ℝ) ^ r))) atTop (𝓝 0) := by
  have hT := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (D / r) c hc).comp
    ((tendsto_rpow_atTop hr).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine hT.congr' (Eventually.of_forall fun W ↦ ?_)
  simp only [Function.comp_apply, neg_mul]
  rw [← Real.rpow_mul (Nat.cast_nonneg _), ← mul_div_assoc, mul_div_cancel_left₀ _ hr.ne']

theorem eventually_measureReal_unitExpSample_powerAverage_abs_ge_le_rpow {k : ℕ} (hk : 0 < k)
    {ε : ℝ} (hε : 0 < ε) (D : ℝ) :
    ∀ᶠ W : ℕ in atTop, (unitExpSample W).real {x | ε ≤ |powerAverage k x - (k.factorial : ℝ)|} ≤
      (W : ℝ) ^ (-D) := by
  let r : ℝ := 1 / (4 * (k : ℝ))
  let B (W : ℕ) := (W : ℝ) ^ r
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hr : 0 < r := by dsimp [r]; positivity
  have hGrow : Tendsto B atTop atTop := (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  have hBias := tendsto_integral_clippedPower k B (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) hGrow
  have hB : ∀ᶠ W : ℕ in atTop, |(∫ x, clippedPower (B W) k x ∂expMeasure 1) - (k.factorial : ℝ)| ≤ ε / 2 := by
    filter_upwards [Metric.tendsto_nhds.mp hBias (ε / 2) (half_pos hε)] with W hW
    simpa only [Real.dist_eq] using hW.le
  let c : ℝ := 2 * (ε / 2) ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hE₁ : Tendsto (fun W : ℕ ↦ (W : ℝ) ^ D * ((W : ℝ) * Real.exp (-(B W)))) atTop (𝓝 0) := by
    have h := tendsto_nat_rpow_mul_exp_neg_rpow (D + 1) r 1 hr zero_lt_one
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with W hW
    have hW' : 0 < (W : ℝ) := by exact_mod_cast hW
    change (W : ℝ) ^ (D + 1) * Real.exp (-(1 * B W)) = _
    rw [one_mul, Real.rpow_add hW', Real.rpow_one, mul_assoc]
  have hE₂ : Tendsto (fun W : ℕ ↦ (W : ℝ) ^ D * (2 * Real.exp (-(c * (W : ℝ) ^ (1 / 2 : ℝ)))))
      atTop (𝓝 0) := by
    have h := (tendsto_nat_rpow_mul_exp_neg_rpow D (1 / 2) c (by norm_num) hc).const_mul 2
    rw [mul_zero] at h
    exact h.congr' (Eventually.of_forall fun _ ↦ by ring)
  have hE : Tendsto (fun W : ℕ ↦ (W : ℝ) ^ D * ((W : ℝ) * Real.exp (-(B W)) +
      2 * Real.exp (-(c * (W : ℝ) ^ (1 / 2 : ℝ))))) atTop (𝓝 0) := by
    simpa only [mul_add, zero_add] using hE₁.add hE₂
  filter_upwards [hB, eventually_ge_atTop (1 : ℕ), hE.eventually_le_const zero_lt_one] with W hb hW hErr
  have hW' : 0 < (W : ℝ) := by exact_mod_cast hW
  have hWn : 0 < W := hW
  have hClip : 0 < B W := Real.rpow_pos_of_pos hW' _
  have hScale : (B W ^ k) ^ 2 = (W : ℝ) ^ (1 / 2 : ℝ) := by
    change (((W : ℝ) ^ r) ^ k) ^ 2 = _
    rw [← pow_mul, ← Real.rpow_mul_natCast hW'.le]
    congr 1
    dsimp [r]
    push_cast
    field_simp
    norm_num
  have hPow : (W : ℝ) / (W : ℝ) ^ (1 / 2 : ℝ) = (W : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      _ = (W : ℝ) ^ ((1 : ℝ) - (1 / 2 : ℝ)) := by rw [Real.rpow_sub hW', Real.rpow_one]
      _ = _ := by norm_num
  have hRewrite : -2 * (W : ℝ) * (ε / 2) ^ 2 / (B W ^ k) ^ 2 = -(c * (W : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [hScale, show -2 * (W : ℝ) * (ε / 2) ^ 2 = -c * (W : ℝ) by dsimp [c]; ring,
      mul_div_assoc, hPow, neg_mul]
  have hBound := measureReal_unitExpSample_powerAverage_abs_ge_le hWn hClip hε hb
  rw [hRewrite] at hBound
  refine hBound.trans ?_
  rw [Real.rpow_neg hW'.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hW' D), mul_comm]
  exact hErr

end NHBandPoisson
