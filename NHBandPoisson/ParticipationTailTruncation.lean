module

public import NHBandPoisson.ExponentialTailCoupling
public import NHBandPoisson.ExponentialCoordinateCountBounds
public import NHBandPoisson.SphericalExtremeCoordinateProcess

/-! Replacing all values below three quarters of log width by
independent truncated values leaves the leading participation fluctuation
asymptotically unchanged compared with the truncated array alone. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Topology

namespace NHBandPoisson

def exponentialSplitThreshold (W : ℕ) : ℝ :=
  (3 / 4 : ℝ) * Real.log (max (W : ℝ) 2)

theorem exponentialSplitThreshold_pos (W : ℕ) : 0 < exponentialSplitThreshold W :=
  mul_pos (by norm_num) (Real.log_pos ((by norm_num : (1 : ℝ) < 2).trans_le (le_max_right _ _)))

theorem exponentialSplitThreshold_eq {W : ℕ} (hW : 2 ≤ W) :
    exponentialSplitThreshold W = (3 / 4 : ℝ) * Real.log W := by
  unfold exponentialSplitThreshold
  rw [max_eq_left (by exact_mod_cast hW : (2 : ℝ) ≤ W)]

def exponentialSplitLaw (W : ℕ) : Measure ((Fin W → ℝ) × (Fin W → ℝ)) :=
  (lowerExponentialSample W (exponentialSplitThreshold W)).prod (unitExpSample W)

instance (W : ℕ) : IsProbabilityMeasure (exponentialSplitLaw W) := by
  let _ := isProbabilityMeasure_lowerExponentialSample W (exponentialSplitThreshold_pos W)
  unfold exponentialSplitLaw
  infer_instance

theorem measurePreserving_split_exponentialSample (W : ℕ) :
    MeasurePreserving (mergeExponentialSample W (exponentialSplitThreshold W))
      (exponentialSplitLaw W) (unitExpSample W) :=
  measurePreserving_mergeExponentialSample W (exponentialSplitThreshold_pos W)

theorem ae_exponentialSplitLaw_bounds (W : ℕ) :
    ∀ᵐ z ∂exponentialSplitLaw W, (∀ j, 0 ≤ z.1 j ∧ z.1 j ≤ exponentialSplitThreshold W) ∧
      ∀ j, 0 ≤ z.2 j := by
  let t := exponentialSplitThreshold W
  let _ := isProbabilityMeasure_lowerExponentialSample W (exponentialSplitThreshold_pos W)
  have hBase : ∀ᵐ x ∂cond (expMeasure 1) (Iic t), 0 ≤ x :=
    (cond_absolutelyContinuous (μ := expMeasure 1)).ae_le ae_unitExp_nonneg
  have hLow : ∀ᵐ x ∂lowerExponentialSample W t, ∀ j, 0 ≤ x j := by
    rw [ae_all_iff]
    intro j
    let _ := cond_isProbabilityMeasure (unitExp_Iic_ne_zero (exponentialSplitThreshold_pos W))
    let h := measurePreserving_eval (fun _ : Fin W ↦ cond (expMeasure 1) (Iic t)) j
    exact ae_of_ae_map h.aemeasurable (h.map_eq.symm ▸ hBase)
  have hU := ae_lowerExponentialSample_le W (exponentialSplitThreshold_pos W)
  have hF : MeasurePreserving Prod.fst (exponentialSplitLaw W) (lowerExponentialSample W t) :=
    measurePreserving_fst
  have hS : MeasurePreserving Prod.snd (exponentialSplitLaw W) (unitExpSample W) :=
    measurePreserving_snd
  filter_upwards [ae_of_ae_map hF.aemeasurable (hF.map_eq.symm ▸ hLow),
    ae_of_ae_map hF.aemeasurable (hF.map_eq.symm ▸ hU),
    ae_of_ae_map hS.aemeasurable (hS.map_eq.symm ▸ ae_unitExpSample_positive W)] with z h₀ h₁ h₂
  exact ⟨fun j ↦ ⟨h₀ j, h₁ j⟩, fun j ↦ (h₂ j).le⟩

theorem abs_exponentialParticipationScore_le {x r : ℝ} (hx : 0 ≤ x) (hr : x ≤ r) :
    |exponentialParticipationScore x| ≤ r ^ 2 + 4 * r + 2 := by
  have hSq := pow_le_pow_left₀ hx hr 2
  unfold exponentialParticipationScore
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg r]

theorem dist_splitParticipationFluctuation_le {W : ℕ} {t r : ℝ}
    (z : (Fin W → ℝ) × (Fin W → ℝ)) (ht : t ≤ r)
    (hLow : ∀ j, 0 ≤ z.1 j ∧ z.1 j ≤ t) (hHigh : ∀ j, 0 ≤ z.2 j ∧ z.2 j ≤ r) :
    dist (exponentialParticipationLinearFluctuation W (mergeExponentialSample W t z))
      (exponentialParticipationLinearFluctuation W z.1) ≤
        (Real.sqrt W)⁻¹ *
          ((centeredExponentialExceedances W (t - Real.log W) z.2).card : ℝ) *
          (2 * (r ^ 2 + 4 * r + 2)) := by
  let C := centeredExponentialExceedances W (t - Real.log W) z.2
  let g := exponentialParticipationScore
  have hEq :
      (∑ j : Fin W, (g (mergeExponentialSample W t z j) - g (z.1 j))) =
        ∑ j ∈ C, (g (z.2 j) - g (z.1 j)) := by
    dsimp [C, centeredExponentialExceedances]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : z.2 j ≤ t
    · have h' : ¬ t - Real.log W < z.2 j - Real.log W := by linarith
      simp [mergeExponentialSample, mergeOnSet, h, h']
    · have h' : t - Real.log W < z.2 j - Real.log W := by linarith [lt_of_not_ge h]
      simp [mergeExponentialSample, mergeOnSet, h, h']
  rw [Real.dist_eq, exponentialParticipationLinearFluctuation, exponentialParticipationLinearFluctuation,
    ← mul_sub, ← Finset.sum_sub_distrib, hEq, abs_mul, abs_of_nonneg (by positivity), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ C, (2 * (r ^ 2 + 4 * r + 2)) := by
      apply Finset.sum_le_sum
      intro j _
      exact (abs_sub _ _).trans (by linarith [abs_exponentialParticipationScore_le (hHigh j).1 (hHigh j).2,
        abs_exponentialParticipationScore_le (hLow j).1 ((hLow j).2.trans ht)])
    _ = _ := by simp [C]

theorem tendsto_exponentialSplitThreshold_sub_log_lt (a : ℝ) :
    ∀ᶠ W : ℕ in atTop, exponentialSplitThreshold W - Real.log W < a := by
  have hLog : Tendsto (fun W : ℕ ↦ Real.log (W : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hLog.eventually_gt_atTop (-4 * a)] with W hW hA
  rw [exponentialSplitThreshold_eq hW]
  linarith

theorem exponentialSplitThreshold_tail_rate {W : ℕ} (hW : 2 ≤ W) :
    Real.exp (-(exponentialSplitThreshold W - Real.log W)) = (W : ℝ) ^ (1 / 4 : ℝ) := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast (show 0 < W by omega)
  rw [exponentialSplitThreshold_eq hW, Real.rpow_def_of_pos hW']
  congr 1
  ring

theorem tendsto_log_sq_mul_inverseEighth :
    Tendsto (fun W : ℕ ↦ Real.log W ^ 2 * (W : ℝ) ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 16 by norm_num)).tendsto_div_nhds_zero
  have h' := (h.comp (tendsto_natCast_atTop_atTop (R := ℝ))).pow 2
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0)] at h'
  refine h'.congr fun W ↦ ?_
  change (Real.log W / (W : ℝ) ^ (1 / 16 : ℝ)) ^ 2 =
    Real.log W ^ 2 * (W : ℝ) ^ (-(1 / 8 : ℝ))
  rw [div_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg W), Real.rpow_neg (Nat.cast_nonneg W)]
  norm_num [div_eq_mul_inv]

set_option maxHeartbeats 1250000 in
theorem tendsto_real_splitParticipationFluctuation_far (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun W : ℕ ↦ (exponentialSplitLaw W).real {z |
      ε < dist (exponentialParticipationLinearFluctuation W
        (mergeExponentialSample W (exponentialSplitThreshold W) z))
        (exponentialParticipationLinearFluctuation W z.1)}) atTop (𝓝 0) := by
  have hLog : Tendsto (fun W : ℕ ↦ Real.log (W : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hErr : Tendsto (fun W : ℕ ↦ 56 * (Real.log W ^ 2 * (W : ℝ) ^ (-(1 / 8 : ℝ)))) atTop (𝓝 0) := by
    simpa using tendsto_log_sq_mul_inverseEighth.const_mul 56
  have hTail : Tendsto (fun W : ℕ ↦ (W : ℝ) ^ (-(1 / 8 : ℝ)) + (W : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) := by
    have hA := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hB := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using hA.add hB
  apply tendsto_order.mpr
  refine ⟨fun b hb ↦ Eventually.of_forall fun _ ↦ hb.trans_le measureReal_nonneg, ?_⟩
  intro b hb
  filter_upwards [eventually_ge_atTop 2, hLog.eventually_ge_atTop 1,
    hErr.eventually (gt_mem_nhds hε), hTail.eventually (gt_mem_nhds hb)] with W hW hL hE hT
  let t := exponentialSplitThreshold W
  let s := Real.log (W : ℝ)
  let M := ⌈(W : ℝ) ^ (3 / 8 : ℝ)⌉₊
  have hW₀ : 0 < W := by omega
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW₀
  have hW₁ : (1 : ℝ) ≤ W := by exact_mod_cast (show 1 ≤ W by omega)
  have hM₁ := Nat.le_ceil ((W : ℝ) ^ (3 / 8 : ℝ))
  have hM₂ : (M : ℝ) ≤ 2 * (W : ℝ) ^ (3 / 8 : ℝ) :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg hW'.le (3 / 8 : ℝ))).le.trans
      (by linarith [Real.one_le_rpow hW₁ (by norm_num : (0 : ℝ) ≤ 3 / 8)])
  have hM : 0 < M := by
    exact_mod_cast (show 0 < (M : ℝ) from (Real.rpow_pos_of_pos hW' (3 / 8 : ℝ)).trans_le hM₁)
  have ht : t ≤ 2 * s := by
    change exponentialSplitThreshold W ≤ 2 * Real.log W
    rw [exponentialSplitThreshold_eq hW]
    linarith
  let A : Set (Fin W → ℝ) := {x | M ≤ (centeredExponentialExceedances W (t - s) x).card}
  let B : Set (Fin W → ℝ) := {x | 2 * s < finiteRealMaximum W x}
  have hA : MeasurableSet A := by
    have h := measurableSet_le (measurable_const (a := (M : ℝ≥0∞)))
      (measurable_centeredExponentialExceedances_cast W (t - s))
    simpa [A] using h
  have hB : MeasurableSet B :=
    measurableSet_lt measurable_const (continuous_finiteRealMaximum W).measurable
  have hCover : ∀ᵐ z ∂exponentialSplitLaw W,
      ε < dist (exponentialParticipationLinearFluctuation W (mergeExponentialSample W t z))
        (exponentialParticipationLinearFluctuation W z.1) → z.2 ∈ A ∪ B := by
    filter_upwards [ae_exponentialSplitLaw_bounds W] with z hz hFar
    by_contra hOutside
    have hMax : finiteRealMaximum W z.2 ≤ 2 * s := le_of_not_gt (fun hf ↦ hOutside (Or.inr hf))
    have hCount : ((centeredExponentialExceedances W (t - s) z.2).card : ℝ) ≤ M := by
      exact_mod_cast (le_of_lt (lt_of_not_ge (fun hf ↦ hOutside (Or.inl hf))))
    have hD := dist_splitParticipationFluctuation_le z ht hz.1 (fun j ↦
      ⟨hz.2 j, (finiteRealMaximum_le_iff hW₀ z.2 (2 * s)).mp hMax j⟩)
    have hL' : 1 ≤ s := hL
    have hQuad : 2 * ((2 * s) ^ 2 + 4 * (2 * s) + 2) ≤ 28 * s ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hL') (show 0 ≤ s by linarith)]
    have hRate : (Real.sqrt W)⁻¹ * (2 * (W : ℝ) ^ (3 / 8 : ℝ)) * (28 * s ^ 2) =
        56 * (s ^ 2 * (W : ℝ) ^ (-(1 / 8 : ℝ))) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hW'.le]
      calc
        _ = 56 * (s ^ 2 * ((W : ℝ) ^ (-(1 / 2 : ℝ)) * (W : ℝ) ^ (3 / 8 : ℝ))) := by ring
        _ = _ := by rw [← Real.rpow_add hW']; norm_num
    have hLe := hD.trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left (hCount.trans hM₂) (by positivity)) hQuad
      (by positivity) (by positivity)).trans_eq hRate)
    exact (hFar.trans_le hLe).not_gt hE
  let _ := isProbabilityMeasure_lowerExponentialSample W (exponentialSplitThreshold_pos W)
  have hS : MeasurePreserving Prod.snd (exponentialSplitLaw W) (unitExpSample W) :=
    measurePreserving_snd
  have hAB := hS.measure_preimage (hA.union hB).nullMeasurableSet
  have hA' : (unitExpSample W).real A ≤ (W : ℝ) ^ (-(1 / 8 : ℝ)) := by
    have h := measureReal_centeredExponentialExceedances_ge_le hW₀ (t - s)
      (by change 0 ≤ t - s + s; linarith [exponentialSplitThreshold_pos W]) M hM
    refine h.trans ?_
    change Real.exp (-(exponentialSplitThreshold W - Real.log W)) / (M : ℝ) ≤ _
    rw [exponentialSplitThreshold_tail_rate hW]
    refine (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hW' _) hM₁).trans_eq ?_
    rw [← Real.rpow_sub hW']
    norm_num
  have hB' : (unitExpSample W).real B ≤ (W : ℝ) ^ (-(1 : ℝ)) := by
    have h := measureReal_unitExpSample_maximum_gt_le hW₀ (t := 2 * s) (by linarith : 0 ≤ 2 * s)
    refine h.trans_eq ?_
    change (W : ℝ) * Real.exp (-(2 * Real.log W)) = _
    rw [show -(2 * Real.log (W : ℝ)) = -Real.log (W : ℝ) + -Real.log (W : ℝ) by ring,
      Real.exp_add, Real.exp_neg, Real.exp_log hW', Real.rpow_neg hW'.le, Real.rpow_one]
    field_simp
  have hMass := ENNReal.toReal_mono (measure_ne_top (exponentialSplitLaw W) _)
    (measure_mono_ae hCover)
  have hPre : (exponentialSplitLaw W).real (Prod.snd ⁻¹' (A ∪ B)) = (unitExpSample W).real (A ∪ B) :=
    congrArg ENNReal.toReal hAB
  exact (hMass.trans (hPre.le.trans ((measureReal_union_le A B).trans (add_le_add hA' hB')))).trans_lt hT

end NHBandPoisson
