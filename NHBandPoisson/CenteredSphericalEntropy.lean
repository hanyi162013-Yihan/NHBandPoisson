module

public import NHBandPoisson.SphericalEntropyExactMean
public import NHBandPoisson.SphericalEntropyCLT

/-! Centering by the exact harmonic-number mean preserves the spherical
entropy CLT and makes each finite-width fluctuation mean zero. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem abs_sphericalEntropyDeficitMean_sub_limit_le_inv (n : ℕ) :
    |sphericalEntropyDeficitMean n - sphericalEntropyDeficitLimit| ≤ (((n + 1 : ℕ) : ℝ))⁻¹ := by
  let N := n + 1
  let w : ℝ := N
  let H : ℝ := harmonic N
  let γ := Real.eulerMascheroniConstant
  have hN : N ≠ 0 := Nat.succ_ne_zero n
  have hw : 0 < w := by dsimp [w, N]; positivity
  have hUp : γ ≤ H - Real.log w := by
    have h := (Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' N).le
    simpa [Real.eulerMascheroniSeq', hN, H, w, γ] using h
  have hLo : H - Real.log (w + 1) ≤ γ := by
    have h := (Real.eulerMascheroniSeq_lt_eulerMascheroniConstant N).le
    simpa only [Real.eulerMascheroniSeq, Nat.cast_add, Nat.cast_one, H, w, γ] using h
  have hLog := Real.log_le_sub_one_of_pos (div_pos (show 0 < w + 1 by linarith) hw)
  rw [Real.log_div (by linarith) hw.ne', add_div, div_self hw.ne', one_div] at hLog
  change |(1 + Real.log w - H) - (1 - γ)| ≤ w⁻¹
  rw [abs_of_nonpos (by linarith)]
  linarith

theorem tendsto_sqrtWidth_mul_entropyMean_sub_limit :
    Tendsto (fun n ↦ Real.sqrt (((n + 1 : ℕ) : ℝ)) *
      (sphericalEntropyDeficitMean n - sphericalEntropyDeficitLimit)) atTop (𝓝 0) := by
  let w (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ)
  have hw n : 0 < w n := by dsimp [w]; positivity
  have hW : Tendsto w atTop atTop := tendsto_atTop_mono
    (fun n ↦ by change (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ); exact_mod_cast Nat.le_succ n)
    tendsto_natCast_atTop_atTop
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
    (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hW))
  simp only [Function.comp_apply]
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt (w n) * (w n)⁻¹ :=
      mul_le_mul_of_nonneg_left (abs_sphericalEntropyDeficitMean_sub_limit_le_inv n) (Real.sqrt_nonneg _)
    _ = (Real.sqrt (w n))⁻¹ := by
      have hs := (Real.sqrt_pos.mpr (hw n)).ne'
      calc
        _ = Real.sqrt (w n) * ((Real.sqrt (w n)) ^ 2)⁻¹ :=
          congrArg (fun t : ℝ ↦ Real.sqrt (w n) * t⁻¹) (Real.sq_sqrt (hw n).le).symm
        _ = _ := by rw [pow_two, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

def centeredSphericalEntropyFluctuation (n : ℕ) (u : Fin (n + 1) → ℝ) : ℝ :=
  Real.sqrt (((n + 1 : ℕ) : ℝ)) * (sphericalEntropyDeficit u - sphericalEntropyDeficitMean n)

theorem continuous_centeredSphericalEntropyFluctuation (n : ℕ) :
    Continuous (centeredSphericalEntropyFluctuation n) :=
  ((continuous_sphericalEntropyDeficit (n + 1)).sub continuous_const).const_mul _

theorem abs_sphericalEntropyDeficit_le {W : ℕ} (u : Fin W → ℝ) (hW : 0 < W)
    (hU : ∀ j, u j ∈ Icc (0 : ℝ) 1) :
    |sphericalEntropyDeficit u| ≤ 1 + (W : ℝ) ^ 2 := by
  have hw : 0 < (W : ℝ) := by exact_mod_cast hW
  unfold sphericalEntropyDeficit
  rw [abs_div, abs_of_pos hw]
  apply (div_le_iff₀ hw).mpr
  calc
    _ ≤ ∑ j, |((W : ℝ) * u j) * Real.log ((W : ℝ) * u j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin W, (1 + (W : ℝ) ^ 2) := Finset.sum_le_sum fun j _ ↦ by
      have h₀ : 0 ≤ (W : ℝ) * u j := mul_nonneg hw.le (hU j).1
      have h₁ : (W : ℝ) * u j ≤ W := mul_le_of_le_one_right hw.le (hU j).2
      exact (abs_mul_log_le_one_add_sq h₀).trans (add_le_add le_rfl (pow_le_pow_left₀ h₀ h₁ 2))
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem memLp_sphericalEntropyDeficit_two (n : ℕ) :
    MemLp (sphericalEntropyDeficit (W := n + 1)) 2 (sphericalCoordinateShareLaw (n + 1)) := by
  refine MemLp.of_bound (continuous_sphericalEntropyDeficit _).aestronglyMeasurable
    (1 + (((n + 1 : ℕ) : ℝ)) ^ 2) ?_
  filter_upwards [ae_all_iff.mpr (fun j : Fin (n + 1) ↦ ae_sphericalCoordinateShareLaw_mem_unitInterval j)] with u hu
  rw [Real.norm_eq_abs]
  exact abs_sphericalEntropyDeficit_le u (Nat.succ_pos n) hu

theorem memLp_centeredSphericalEntropyFluctuation_two (n : ℕ) :
    MemLp (centeredSphericalEntropyFluctuation n) 2 (sphericalCoordinateShareLaw (n + 1)) :=
  ((memLp_sphericalEntropyDeficit_two n).sub (memLp_const _)).const_mul _

theorem integral_centeredSphericalEntropyFluctuation (n : ℕ) :
    (∫ u, centeredSphericalEntropyFluctuation n u ∂sphericalCoordinateShareLaw (n + 1)) = 0 := by
  unfold centeredSphericalEntropyFluctuation
  rw [integral_const_mul, integral_sub ((memLp_sphericalEntropyDeficit_two n).integrable one_le_two)
    (integrable_const _), integral_sphericalEntropyDeficit, integral_const, probReal_univ, one_smul, sub_self, mul_zero]

def centeredSphericalEntropyFluctuationLaw (n : ℕ) : ProbabilityMeasure ℝ :=
  observationLaw (sphericalCoordinateShareLaw (n + 1))
    (continuous_centeredSphericalEntropyFluctuation n).measurable

theorem tendsto_centeredSphericalEntropyFluctuationLaw :
    Tendsto centeredSphericalEntropyFluctuationLaw atTop (𝓝 sphericalEntropyGaussianLaw) := by
  let F n := sphericalEntropyFluctuation (n + 1)
  let G n := centeredSphericalEntropyFluctuation n
  let μ n := sphericalCoordinateShareLaw (n + 1)
  have hF n : Measurable (F n) := (continuous_sphericalEntropyFluctuation _).measurable
  have hG n : Measurable (G n) := (continuous_centeredSphericalEntropyFluctuation _).measurable
  have h := tendsto_sphericalEntropyFluctuationLaw.comp (tendsto_add_atTop_nat 1)
  apply tendsto_observationLaw_of_dist_tendsto_zero μ hF hG h
  intro ε hε
  apply tendsto_const_nhds.congr'
  filter_upwards [((tendsto_zero_iff_abs_tendsto_zero _).mp tendsto_sqrtWidth_mul_entropyMean_sub_limit).eventually
    (gt_mem_nhds hε)] with n hn
  have hDist u : dist (F n u) (G n u) =
      |Real.sqrt (((n + 1 : ℕ) : ℝ)) * (sphericalEntropyDeficitMean n - sphericalEntropyDeficitLimit)| := by
    rw [Real.dist_eq]
    congr 1
    unfold F G sphericalEntropyFluctuation centeredSphericalEntropyFluctuation
    ring
  have hn' : |Real.sqrt (((n + 1 : ℕ) : ℝ)) *
      (sphericalEntropyDeficitMean n - sphericalEntropyDeficitLimit)| < ε := hn
  have hSet : {u | ε < dist (F n u) (G n u)} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro u hu
    exact (not_lt_of_ge hn'.le) (by simpa only [Set.mem_ofPred_eq, hDist] using hu)
  rw [hSet]
  exact measureReal_empty.symm

end NHBandPoisson
