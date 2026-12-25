module

public import NHBandPoisson.QuadraticRingMassIncrementMoments
public import NHBandPoisson.RingMassGeometricDeficit

/-! The Gaussian reference has even moments of square-root mass
increments on the same square-root scale as the mass increments. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace NHBandPoisson

theorem exists_integral_scaledLogIncrement_evenPow_quadraticRing_le {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (p : ℕ) :
    ∃ K > (0:ℝ), ∀ {q W : ℝ}, 0 ≤ q → q ≤ 1-δ → 0 < W → ∀ k : ℕ,
      ∀ s t : unitInterval, s ≠ t →
        let Q := (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k+1)))
        let T := ringIncrementPathReadout (k+1) (Real.sqrt (W/((k+1:ℕ):ℝ)))
        let F (y : RingIncrements (k+1)) := |T y s-T y t|/Real.sqrt (dist s t)
        Integrable (fun y ↦ (F y)^(p*2)) Q ∧ (∫ y, (F y)^(p*2) ∂Q) ≤ K := by
  obtain ⟨K,hK,hTail⟩ := exists_integral_evenPow_le_of_gaussianTail (C := 2)
    (show 0 < δ/9 by positivity) le_rfl p
  refine ⟨K,hK,?_⟩
  intro q W hq hBulk hW k s t hst Q T F
  let μ := (quadraticRingInterpolatedPathLaw q W (k+1) : Measure C(unitInterval, ℝ))
  let G (f : C(unitInterval, ℝ)) := |f s-f t|/Real.sqrt (dist s t)
  have hG : Continuous G := (((continuous_eval_const s).sub (continuous_eval_const t)).abs).div_const _
  have hT : Measurable T := (continuous_ringIncrementPathReadout _ _).measurable
  have hMap : Q.map T = μ := congrArg ProbabilityMeasure.toMeasure
    (quadraticRingGaussianIncrementLaw_map_path q W k)
  obtain ⟨hI,hB⟩ := hTail μ hG.measurable.aemeasurable
    (ae_of_all _ fun _ ↦ div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
    (fun _ hx ↦ measureReal_quadraticRingInterpolatedPath_scaledIncrement_tail
      hq hδ hδ' hBulk hW (Nat.succ_pos k) hst hx)
  have hM := (hG.fun_pow (p*2)).aestronglyMeasurable (μ := Q.map T)
  refine ⟨(integrable_map_measure hM hT.aemeasurable).mp (hMap.symm ▸ hI),?_⟩
  change (∫ y, (G (T y))^(p*2) ∂Q) ≤ K
  rw [← integral_map hT.aemeasurable hM,hMap]
  exact hB

set_option maxHeartbeats 3600000 in
theorem exists_integral_sqrtMassIncrement_evenPow_quadraticRing_le
    {δ A : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hA : 0 < A) (p : ℕ) (hp : 0 < p) :
    ∃ C > (0:ℝ), ∀ {q W : ℝ}, 0 ≤ q → q ≤ 1-δ → 0 < W → ∀ k : ℕ,
      ((k+1:ℕ):ℝ)/W ≤ A → ∀ s t : unitInterval,
        let Q := (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k+1)))
        let S := ringScaledBlockMassReadout (k+1) W
        (∫ y, (Real.sqrt (S y s)-Real.sqrt (S y t))^(p*2) ∂Q) ≤ C*(dist s t)^p := by
  obtain ⟨B,hB,hNorm⟩ := exists_integral_norm_pow_quadraticRingScaledBlockMassReadout_le
    hδ hδ' hA (p*2) (by positivity)
  obtain ⟨K,hK,hLog⟩ := exists_integral_scaledLogIncrement_evenPow_quadraticRing_le hδ hδ' (p*2)
  refine ⟨(A/2)^p*(Real.sqrt B*Real.sqrt K),by positivity,?_⟩
  intro q W hq hBulk hW k hRatio s t Q S
  by_cases hst : s=t
  · subst t
    simp [hp.ne']
  let L := k+1
  let a := Real.sqrt ((L:ℝ)/W)
  let T := ringIncrementPathReadout L (Real.sqrt (W/(L:ℝ)))
  let d := dist s t
  let F (y : RingIncrements L) := ‖S y‖^p
  let U (y : RingIncrements L) := |T y s-T y t|/Real.sqrt d
  let G (y : RingIncrements L) := (U y)^(p*2)
  have hd : 0 < d := dist_pos.mpr hst
  have hA₀ : a^2 ≤ A := (Real.sq_sqrt (div_nonneg (Nat.cast_nonneg L) hW.le)).trans_le hRatio
  have hS : Continuous S := continuous_ringScaledBlockMassReadout (Nat.succ_pos _) W
  have hT : Continuous T := continuous_ringIncrementPathReadout _ _
  have hF : Continuous F := hS.norm.fun_pow _
  have hU : Continuous U := ((((continuous_eval_const s).comp hT).sub
    ((continuous_eval_const t).comp hT)).abs).div_const _
  have hG : Continuous G := hU.fun_pow _
  have hF₀ (y : RingIncrements L) : 0 ≤ F y := pow_nonneg (norm_nonneg _) _
  have hG₀ (y : RingIncrements L) : 0 ≤ G y := by dsimp [G,U]; positivity
  have hFI : Integrable (fun y ↦ (F y)^2) Q := by
    apply integrable_of_measurable_abs_le (M := (2*(L:ℝ))^(p*2)) (hF.measurable.pow_const 2)
    intro y
    change |(‖S y‖^p)^2| ≤ _
    rw [← pow_mul,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_ringScaledBlockMassReadout_le_length k hW y) _
  have hFB : (∫ y, (F y)^2 ∂Q) ≤ B := by
    simpa only [F,← pow_mul] using hNorm hq hBulk hW k hRatio
  have hg := hLog hq hBulk hW k s t hst
  have hGI : Integrable (fun y ↦ (G y)^2) Q := by simpa only [G,pow_mul] using hg.1
  have hGB : (∫ y, (G y)^2 ∂Q) ≤ K := by simpa only [G,pow_mul] using hg.2
  have hFLp := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mpr hFI
  have hGLp := (memLp_two_iff_integrable_sq hG.aestronglyMeasurable).mpr hGI
  have hProd := hFLp.integrable_mul hGLp
  have hProdB : (∫ y, F y*G y ∂Q) ≤ Real.sqrt B*Real.sqrt K := by
    have h := integral_mul_norm_le_sqrt_integral_sq hFLp hGLp
    simp_rw [Real.norm_of_nonneg (hF₀ _),Real.norm_of_nonneg (hG₀ _)] at h
    exact h.trans (mul_le_mul (Real.sqrt_le_sqrt hFB) (Real.sqrt_le_sqrt hGB)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  let c := (A/2)^p*d^p
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let H (y : RingIncrements L) := (Real.sqrt (S y s)-Real.sqrt (S y t))^(p*2)
  have hH : Continuous H := (((Real.continuous_sqrt.comp ((continuous_eval_const s).comp hS)).sub
    (Real.continuous_sqrt.comp ((continuous_eval_const t).comp hS)))).fun_pow _
  have hLe (y : RingIncrements L) : H y ≤ c*(F y*G y) := by
    have hs : 0 < S y s := ringScaledBlockMassPath_pos (Nat.succ_pos k) a (T y) s
    have ht : 0 < S y t := ringScaledBlockMassPath_pos (Nat.succ_pos k) a (T y) t
    have hBound (u : unitInterval) : S y u ≤ ‖S y‖ :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (S y).norm_coe_le_norm u)
    have h := sqrt_mass_sub_sq_le_mul_log_sub_sq hs ht
    change _ ≤ (S y s+S y t)*
      (Real.log (ringScaledBlockMassPath L a (T y) s)-Real.log (ringScaledBlockMassPath L a (T y) t))^2/4 at h
    rw [log_ringScaledBlockMassPath_sub (Nat.succ_pos k),mul_pow,← mul_assoc] at h
    have hm : (S y s+S y t)*a^2 ≤ 2*‖S y‖*A := by
      have hb := add_le_add (hBound s) (hBound t)
      rw [← two_mul] at hb
      exact mul_le_mul hb hA₀ (sq_nonneg _) (by positivity)
    have hb := h.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm (sq_nonneg (T y s-T y t))) (by norm_num : (0:ℝ) ≤ 4))
    have he : ((2*‖S y‖)*A)*(T y s-T y t)^2/4 = (A/2*d)*(‖S y‖*(U y)^2) := by
      dsimp only [U]
      rw [div_pow,sq_abs,Real.sq_sqrt hd.le]
      field_simp [hd.ne']
      ring
    rw [he] at hb
    have hv := pow_le_pow_left₀ (sq_nonneg _) hb p
    rw [← pow_mul,Nat.mul_comm 2 p] at hv
    refine hv.trans_eq ?_
    dsimp only [c,F,G]
    rw [mul_pow,mul_pow (A/2),mul_pow ‖S y‖,← pow_mul,Nat.mul_comm 2 p]
  have hI : Integrable H Q := by
    apply (hProd.const_mul c).mono' hH.aestronglyMeasurable
    exact ae_of_all _ fun y ↦ by
      have hp : 0 ≤ H y := by unfold H; rw [pow_mul]; exact sq_nonneg _
      rw [Real.norm_of_nonneg hp]
      exact hLe y
  calc
    _ ≤ ∫ y, c*(F y*G y) ∂Q := integral_mono hI (hProd.const_mul c) hLe
    _ ≤ c*(Real.sqrt B*Real.sqrt K) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hProdB hc
    _ = _ := by dsimp [c,d]; ring

theorem exists_integral_sqrtMassIncrement_fourth_quadraticRing_le
    {δ A : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hA : 0 < A) :
    ∃ C > (0:ℝ), ∀ {q W : ℝ}, 0 ≤ q → q ≤ 1-δ → 0 < W → ∀ k : ℕ,
      ((k+1:ℕ):ℝ)/W ≤ A → ∀ s t : unitInterval,
        let Q := (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k+1)))
        let S := ringScaledBlockMassReadout (k+1) W
        (∫ y, (Real.sqrt (S y s)-Real.sqrt (S y t))^4 ∂Q) ≤ C*(dist s t)^2 :=
  exists_integral_sqrtMassIncrement_evenPow_quadraticRing_le hδ hδ' hA 2 (by decide)

end NHBandPoisson
