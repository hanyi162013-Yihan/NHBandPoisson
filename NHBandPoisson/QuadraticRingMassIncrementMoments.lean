module

public import NHBandPoisson.QuadraticRingNormalizedMassMoments
public import NHBandPoisson.CriticalRingMassIncrementBound
public import NHBandPoisson.GaussianTailEvenMoments

/-! The Gaussian reference mass readout has uniform increment
moments at the square-root scale of the time separation. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace NHBandPoisson

theorem ringScaledBlockMassPath_pos {ℓ : ℕ} (hℓ : 0 < ℓ) (a : ℝ)
    (f : C(unitInterval, ℝ)) (t : unitInterval) : 0 < ringScaledBlockMassPath ℓ a f t := by
  change 0 < (ringPathSiteMean ℓ (exponentialPath a f))⁻¹*Real.exp (a*f t)
  exact mul_pos (inv_pos.mpr (ringPathSiteMean_exponentialPath_pos hℓ a f)) (Real.exp_pos _)

theorem log_ringScaledBlockMassPath_sub {ℓ : ℕ} (hℓ : 0 < ℓ) (a : ℝ)
    (f : C(unitInterval, ℝ)) (s t : unitInterval) :
    Real.log (ringScaledBlockMassPath ℓ a f s)-Real.log (ringScaledBlockMassPath ℓ a f t) =
      a*(f s-f t) := by
  let d := ringPathSiteMean ℓ (exponentialPath a f)
  have hd := ringPathSiteMean_exponentialPath_pos hℓ a f
  change Real.log (d⁻¹*Real.exp (a*f s))-Real.log (d⁻¹*Real.exp (a*f t)) = _
  rw [Real.log_mul (inv_pos.mpr hd).ne' (Real.exp_pos _).ne',
    Real.log_mul (inv_pos.mpr hd).ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp]
  ring

theorem measureReal_quadraticRingInterpolatedPath_scaledIncrement_tail
    {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ)
    (hW : 0 < W) {ℓ : ℕ} (hℓ : 0 < ℓ) {s t : unitInterval} (hst : s ≠ t) {x : ℝ} (hx : 0 ≤ x) :
    (quadraticRingInterpolatedPathLaw q W ℓ : Measure C(unitInterval, ℝ)).real
      {f | x < |f s-f t|/Real.sqrt (dist s t)} ≤ 2*Real.exp (-(δ/9)*x^2) := by
  let d := dist s t
  let a := 2*δ/9
  have ha : 0 < a := by dsimp [a]; positivity
  have hd : 0 < d := dist_pos.mpr hst
  have hv : dist s t/(2*δ/9) ≤ ((d/a).toNNReal:ℝ) := by
    rw [Real.coe_toNNReal _ (div_nonneg hd.le ha.le)]
  have hx' : 0 ≤ x*Real.sqrt d := mul_nonneg hx (Real.sqrt_nonneg _)
  have h := measureReal_abs_gt_le_of_subgaussian
    (hasSubgaussianMGF_quadraticRingInterpolatedPath_eval_sub hq hδ hδ' hBulk hW hℓ s t hv) hx'
  rw [Real.coe_toNNReal _ (div_nonneg hd.le ha.le)] at h
  have he : -(x*Real.sqrt d)^2/(2*(d/a)) = -(δ/9)*x^2 := by
    rw [mul_pow,Real.sq_sqrt hd.le]
    dsimp [a]
    field_simp [hd.ne',hδ.ne']
  have hSet : {f : C(unitInterval, ℝ) | x < |f s-f t|/Real.sqrt d} =
      {f | x*Real.sqrt d < |f s-f t|} := by
    ext f
    exact lt_div_iff₀ (Real.sqrt_pos.mpr hd)
  rw [hSet]
  exact he ▸ h

theorem exists_integral_abs_massIncrement_pow_quadraticRing_le
    {δ A : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hA : 0 < A) (p : ℕ) (hp : 0 < p) :
    ∃ K > (0:ℝ), ∀ {q W : ℝ}, 0 ≤ q → q ≤ 1-δ → 0 < W → ∀ k : ℕ,
      ((k+1:ℕ):ℝ)/W ≤ A → ∀ s t : unitInterval,
        let Q := (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k+1)))
        let S := ringScaledBlockMassReadout (k+1) W
        (∫ y, |S y s-S y t|^p ∂Q) ≤ K*(Real.sqrt (dist s t))^p := by
  obtain ⟨B,hB,hMom⟩ := exists_integral_norm_pow_quadraticRingScaledBlockMassReadout_le
    hδ hδ' hA (p*2) (by positivity)
  obtain ⟨D,hD,hTail⟩ := exists_integral_evenPow_le_of_gaussianTail (C := 2)
    (show 0 < δ/9 by positivity) le_rfl p
  let K := (Real.sqrt A)^p*(Real.sqrt B*Real.sqrt D)
  have hK : 0 < K := by
    unfold K
    exact mul_pos (pow_pos (Real.sqrt_pos.mpr hA) _) (mul_pos (Real.sqrt_pos.mpr hB) (Real.sqrt_pos.mpr hD))
  refine ⟨K,hK,?_⟩
  intro q W hq hBulk hW k hRatio s t Q S
  by_cases hst : s=t
  · subst t
    simp [hp.ne']
  let ℓ := k+1
  let a := Real.sqrt ((ℓ:ℝ)/W)
  let T := ringIncrementPathReadout ℓ (Real.sqrt (W/(ℓ:ℝ)))
  let μ := (quadraticRingInterpolatedPathLaw q W ℓ : Measure C(unitInterval, ℝ))
  let d := dist s t
  let U (f : C(unitInterval, ℝ)) := |f s-f t|/Real.sqrt d
  let F (y : RingIncrements ℓ) := ‖S y‖^p
  let Y (y : RingIncrements ℓ) := (U (T y))^p
  have hd : 0 < d := dist_pos.mpr hst
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  let _ : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  have hT : Measurable T := (continuous_ringIncrementPathReadout _ _).measurable
  have hU : Continuous U := (((continuous_eval_const s).sub (continuous_eval_const t)).abs).div_const _
  have hMap : Q.map T = μ := congrArg ProbabilityMeasure.toMeasure
    (quadraticRingGaussianIncrementLaw_map_path q W k)
  obtain ⟨hUmem,hUB⟩ := hTail μ hU.measurable.aemeasurable
    (ae_of_all _ fun f ↦ div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
    (fun x hx ↦ measureReal_quadraticRingInterpolatedPath_scaledIncrement_tail
      hq hδ hδ' hBulk hW (Nat.succ_pos k) hst hx)
  have hYsq : Integrable (fun y ↦ (Y y)^2) Q ∧ (∫ y, (Y y)^2 ∂Q) ≤ D := by
    have hU₂ := (hU.fun_pow (p*2)).aestronglyMeasurable (μ := Q.map T)
    have hI : Integrable (fun f ↦ (U f)^(p*2)) (Q.map T) := hMap.symm ▸ hUmem
    have hIt : Integrable (fun y ↦ (U (T y))^(p*2)) Q :=
      (integrable_map_measure hU₂ hT.aemeasurable).mp hI
    refine ⟨by simpa only [Y,pow_mul] using hIt,?_⟩
    simp only [Y,← pow_mul]
    rw [← integral_map hT.aemeasurable hU₂,hMap]
    exact hUB
  have hFMeas : Measurable F := ((continuous_ringScaledBlockMassReadout (Nat.succ_pos k) W).norm.fun_pow p).measurable
  have hYLp : MemLp Y 2 Q := (memLp_two_iff_integrable_sq
    ((hU.measurable.comp hT).pow_const p).aestronglyMeasurable).mpr hYsq.1
  have hFsq : Integrable (fun y ↦ (F y)^2) Q := by
    apply integrable_of_measurable_abs_le (M := (2*(ℓ:ℝ))^(p*2)) (hFMeas.pow_const 2)
    intro y
    change |(‖S y‖^p)^2| ≤ _
    rw [← pow_mul,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_ringScaledBlockMassReadout_le_length k hW y) _
  have hFLp := (memLp_two_iff_integrable_sq hFMeas.aestronglyMeasurable).mpr hFsq
  have hProd := hFLp.integrable_mul hYLp
  have hProduct : (∫ y, F y*Y y ∂Q) ≤ Real.sqrt B*Real.sqrt D := by
    have h := integral_mul_norm_le_sqrt_integral_sq hFLp hYLp
    have hEq (y : RingIncrements ℓ) : ‖F y‖*‖Y y‖ = F y*Y y := by
      have hF₀ : 0 ≤ F y := pow_nonneg (norm_nonneg _) _
      have hY₀ : 0 ≤ Y y := pow_nonneg (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) _
      rw [Real.norm_of_nonneg hF₀,Real.norm_of_nonneg hY₀]
    simp_rw [hEq] at h
    refine h.trans (mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt hYsq.2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    simpa only [F,← pow_mul] using hMom hq hBulk hW k hRatio
  let c := (Real.sqrt d)^p*a^p
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hLe (y : RingIncrements ℓ) : |S y s-S y t|^p ≤ c*(F y*Y y) := by
    have hs : 0 < S y s := ringScaledBlockMassPath_pos (Nat.succ_pos k) a (T y) s
    have ht : 0 < S y t := ringScaledBlockMassPath_pos (Nat.succ_pos k) a (T y) t
    have hU (v : unitInterval) : S y v ≤ ‖S y‖ :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (S y).norm_coe_le_norm v)
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_mul_abs_log_sub hs ht (hU s) (hU t)) p
    change |S y s-S y t|^p ≤ (‖S y‖ * |Real.log (ringScaledBlockMassPath ℓ a (T y) s) -
      Real.log (ringScaledBlockMassPath ℓ a (T y) t)|)^p at h
    rw [log_ringScaledBlockMassPath_sub (Nat.succ_pos k),abs_mul,abs_of_nonneg ha,mul_pow,mul_pow] at h
    refine h.trans_eq ?_
    dsimp [c,F,Y,U]
    rw [div_pow]
    field_simp [(Real.sqrt_pos.mpr hd).ne']
  have hM := continuous_ringScaledBlockMassReadout (Nat.succ_pos k) W
  have hC : Continuous (fun y ↦ |S y s-S y t|^p) :=
    ((((continuous_eval_const s).comp hM).sub ((continuous_eval_const t).comp hM)).abs).fun_pow p
  have hI : Integrable (fun y ↦ |S y s-S y t|^p) Q := by
    refine (hProd.const_mul c).mono' hC.aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) p)]
    exact hLe y
  calc
    _ ≤ ∫ y, c*(F y*Y y) ∂Q := integral_mono hI (hProd.const_mul c) hLe
    _ ≤ c*(Real.sqrt B*Real.sqrt D) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hProduct hc
    _ ≤ K*(Real.sqrt d)^p := by
      have hA' : a^p ≤ (Real.sqrt A)^p := pow_le_pow_left₀ ha (Real.sqrt_le_sqrt hRatio) _
      dsimp only [c,K]
      nlinarith only [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hA' (pow_nonneg (Real.sqrt_nonneg d) p))
        (mul_nonneg (Real.sqrt_nonneg B) (Real.sqrt_nonneg D))]

end NHBandPoisson
