module

public import NHBandPoisson.ConditionalLowerTailDeficitLaw
public import NHBandPoisson.ExponentialLowerTailDeficitEnvelope
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The conditional tail correction can be integrated with any fixed
polynomial weight, both with its sign and in absolute value. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

private theorem integrableOn_pow_mul_exp_neg {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t^k*Real.exp (-β*t)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=(k:ℝ)) (b:=β)
    (by linarith [Nat.cast_nonneg (α:=ℝ) k]) zero_lt_one hβ
  simpa only [Real.rpow_one,Real.rpow_natCast] using h

private theorem integral_pow_mul_exp_neg {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    (∫ t in Ioi (0:ℝ), t^k*Real.exp (-β*t)) = Real.Gamma ((k:ℝ)+1)/β^(k+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(k:ℝ)+1) (by positivity) hβ
  simp only [add_sub_cancel_right,Real.rpow_natCast] at h
  rw [← Nat.cast_succ k,Real.rpow_natCast,div_pow,one_pow] at h
  simp only [div_eq_mul_inv,neg_mul,Nat.cast_succ,one_mul] at h ⊢
  exact h.trans (mul_comm _ _)

set_option maxHeartbeats 6100000 in
theorem tendsto_integral_weighted_lowerTailDeficitCorrection
    (μ : ProbabilityMeasure ℝ) (hμ : ∀ᵐ y ∂(μ : Measure ℝ), 0 ≤ y)
    (hAtom : ∀ y, (μ : Measure ℝ) {y} = 0)
    (hPos : ∀ x > 0, 0 < (μ : Measure ℝ).real (Iic x)) {β C κ : ℝ} (hβ : 0 < β) (hC : 0 < C)
    (hTail : Tendsto (fun x : ℝ ↦ Real.exp (β/x)*(μ : Measure ℝ).real (Iic x))
      (𝓝[>] (0:ℝ)) (𝓝 C))
    (hSlope : Tendsto (fun x : ℝ ↦ (Real.exp (β/x)*(μ : Measure ℝ).real (Iic x)-C)/x)
      (𝓝[>] (0:ℝ)) (𝓝 κ)) (k : ℕ) :
    let S (x t : ℝ) := ((lowerTailDeficitLaw μ x : Measure ℝ).real (Ioi t)-Real.exp (-β*t))/x
    let L := Real.Gamma ((k:ℝ)+3)/β^(k+2)
    Tendsto (fun x : ℝ ↦ ∫ t in Ioi (0:ℝ), t^k*S x t) (𝓝[>] (0:ℝ)) (𝓝 (-L)) ∧
    Tendsto (fun x : ℝ ↦ ∫ t in Ioi (0:ℝ), t^k*|S x t|) (𝓝[>] (0:ℝ)) (𝓝 L) := by
  intro S L
  let F (x : ℝ) := (μ : Measure ℝ).real (Iic x)
  let E (t : ℝ) := Real.exp (-β*t)
  let V (x t : ℝ) := t^k*S x t
  let D (t : ℝ) := t^k*(-(β*t^2)*E t)
  let ν := volume.restrict (Ioi (0:ℝ))
  have hNonneg (x : ℝ) : 0 ≤ F x := measureReal_nonneg
  have hZero (x : ℝ) (hx : x ≤ 0) : F x = 0 := by
    have hNe : ∀ᵐ y ∂(μ : Measure ℝ), y ≠ 0 := compl_mem_ae_iff.mpr (hAtom 0)
    have hM : (μ : Measure ℝ) (Iic x) = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hμ,hNe] with y hy hne
      exact ((lt_of_le_of_ne hy hne.symm).trans_le' hx).not_ge
    unfold F
    rw [measureReal_def,hM,ENNReal.toReal_zero]
  obtain ⟨K,hK,hBound⟩ := eventually_abs_lowerTailRatio_correction_le hβ hC hNonneg hZero hTail hSlope
  let B (t : ℝ) := t^k*((K+2*β*t^2+10*t)*E t)
  have hB : Integrable B ν := by
    have h := (((integrableOn_pow_mul_exp_neg hβ k).const_mul K).add
      ((integrableOn_pow_mul_exp_neg hβ (k+2)).const_mul (2*β))).add
      ((integrableOn_pow_mul_exp_neg hβ (k+1)).const_mul 10)
    refine h.congr (ae_of_all _ fun t ↦ ?_)
    change K*(t^k*E t)+(2*β)*(t^(k+2)*E t)+10*(t^(k+1)*E t) = B t
    unfold B
    rw [pow_add t k 2,pow_succ t k]
    ring
  have hM (x : ℝ) : AEStronglyMeasurable (V x) ν := by
    let P := (lowerTailDeficitLaw μ x : Measure ℝ)
    have hP : Measurable (fun t : ℝ ↦ P.real (Ioi t)) :=
      (show Antitone (fun t : ℝ ↦ P.real (Ioi t)) from
        fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)).measurable
    have hE : Continuous E := Real.continuous_exp.comp (continuous_id.const_mul (-β))
    exact ((continuous_id.pow k).measurable.mul ((hP.sub hE.measurable).div_const x)).aestronglyMeasurable
  have hX : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hBd : ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ᵐ t ∂ν, ‖V x t‖ ≤ B t := by
    filter_upwards [hX,hBound] with x hx hBound
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    have hT : 0 ≤ t := (show 0 < t from ht).le
    change ‖t^k*S x t‖ ≤ B t
    rw [norm_mul,Real.norm_of_nonneg (pow_nonneg hT _),Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hT _)
    unfold S
    rw [measureReal_lowerTailDeficitLaw_Ioi μ hAtom hx (hPos x hx),ite_eq_left hT]
    exact hBound t hT
  have hPC := (tendsto_lowerTailDeficitLaw_exponential μ hAtom hPos hβ hC hTail hSlope).2
  have hPt : ∀ᵐ t ∂ν, Tendsto (fun x ↦ V x t) (𝓝[>] 0) (𝓝 (D t)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    exact (hPC t (show 0 < t from ht).le).const_mul (t^k)
  have hES (t : ℝ) : D t = (-β)*(t^(k+2)*E t) := by unfold D; rw [pow_add]; ring
  have hEA (t : ℝ) (ht : 0 ≤ t) : ‖D t‖ = β*(t^(k+2)*E t) := by
    rw [hES,neg_mul, norm_neg,Real.norm_of_nonneg (by unfold E; positivity)]
  have hEI : β*(∫ t, t^(k+2)*E t ∂ν) = L := by
    unfold L E ν
    rw [integral_pow_mul_exp_neg hβ]
    rw [show (((k+2:ℕ):ℝ)+1) = (k:ℝ)+3 by push_cast; ring,pow_succ]
    field_simp [hβ.ne']
  have hSI : (∫ t, D t ∂ν) = -L := by
    simp_rw [hES]
    rw [integral_const_mul,neg_mul,hEI]
  have hAI : (∫ t, ‖D t‖ ∂ν) = L := by
    calc
      _ = ∫ t, β*(t^(k+2)*E t) ∂ν := integral_congr_ae (by
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
        exact hEA t (show 0 < t from ht).le)
      _ = _ := by rw [integral_const_mul,hEI]
  have hS := tendsto_integral_filter_of_dominated_convergence B (Eventually.of_forall hM) hBd hB hPt
  have hA := tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall fun x ↦ (hM x).norm) (hBd.mono fun _ hx ↦ hx.mono fun _ ht ↦ by
      rwa [Real.norm_of_nonneg (norm_nonneg _)]) hB
      (hPt.mono fun _ ht ↦ ht.norm)
  rw [hSI] at hS
  rw [hAI] at hA
  refine ⟨hS,hA.congr fun x ↦ ?_⟩
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  unfold V
  rw [norm_mul,Real.norm_of_nonneg (pow_nonneg (show 0 < t from ht).le _),Real.norm_eq_abs]

end NHBandPoisson
