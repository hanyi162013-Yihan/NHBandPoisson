module

public import NHBandPoisson.NormalizedMeromorphicCompanion
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Complex.RealDeriv

/-! A local companion quotient is controlled by the variation of the
logarithm of the derivative along a segment. -/

@[expose] public section

open MeasureTheory Set
open scoped Interval InnerProductSpace

namespace NHBandPoisson

private theorem hasDerivAt_log_norm_curve {g : ℝ → ℂ} {u : ℝ} {g' : ℂ}
    (hg : HasDerivAt g g' u) (hu : g u≠0) :
    HasDerivAt (fun t ↦ Real.log ‖g t‖) (⟪g u,g'⟫_ℝ/‖g u‖^2) u := by
  have h₂ := hg.norm_sq.log (pow_ne_zero _ (norm_ne_zero_iff.mpr hu))
  convert h₂.const_mul ((1:ℝ)/2) using 1
  · ext t
    rw [Real.log_pow]
    norm_num
    ring
  · ring

private theorem hasDerivAt_complex_line {f : ℂ → ℂ} {d x h : ℂ} {t : ℝ}
    (hf : HasDerivAt f d (x+(t:ℂ)*h)) :
    HasDerivAt (fun u : ℝ ↦ f (x+(u:ℂ)*h)) (d*h) t := by
  have ht : HasDerivAt (fun u : ℝ ↦ (u:ℂ)) 1 t := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have hγ : HasDerivAt (fun u : ℝ ↦ x+(u:ℂ)*h) h t := by
    simpa only [one_mul] using (ht.mul_const h).const_add x
  have hF := hf.complexToReal_fderiv.comp_hasDerivAt t hγ
  change HasDerivAt (f ∘ fun u : ℝ ↦ x+(u:ℂ)*h) (d*h) t
  simpa only [smul_apply, one_apply_eq_self, smul_eq_mul] using hF

set_option maxHeartbeats 1900000 in
theorem log_norm_normalizedMeromorphicCompanion_le_segment
    {f : ℂ → ℂ} {x h : ℂ} (hh : h≠0)
    (hA : ∀ t∈Icc (0:ℝ) 1, AnalyticAt ℂ f (x+(t:ℂ)*h))
    (hNZ : ∀ t∈Icc (0:ℝ) 1, deriv f (x+(t:ℂ)*h)≠0) :
    Real.log ‖normalizedMeromorphicCompanion f x (x+h)‖ ≤
      ‖h‖*(∫ t in (0:ℝ)..1, ‖deriv (deriv f) (x+(t:ℂ)*h)‖/‖deriv f (x+(t:ℂ)*h)‖) := by
  let γ (t : ℝ) := x+(t:ℂ)*h
  let g (t : ℝ) := deriv f (γ t)
  let g₂ (t : ℝ) := deriv (deriv f) (γ t)
  let B (t : ℝ) := ‖g₂ t‖/‖g t‖
  let L (t : ℝ) := ⟪g t, g₂ t*h⟫_ℝ/‖g t‖^2
  have hg₀ : g 0 = deriv f x := by simp [g,γ]
  have hγ₁ : γ 1=x+h := by simp [γ]
  have h₀ : (0:ℝ)∈Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hγ : Continuous γ := by dsimp [γ]; fun_prop
  have hG : ContinuousOn g (Icc 0 1) := by
    intro t ht
    have hf' : ContinuousAt (deriv f) (γ t) := (hA t ht).deriv.continuousAt
    have he : ContinuousAt (deriv f ∘ γ) t := hf'.comp (hγ.continuousAt (x := t))
    exact he.continuousWithinAt
  have hG₂ : ContinuousOn g₂ (Icc 0 1) := by
    intro t ht
    have hf' : ContinuousAt (deriv (deriv f)) (γ t) := (hA t ht).deriv.deriv.continuousAt
    have he : ContinuousAt (deriv (deriv f) ∘ γ) t := hf'.comp (hγ.continuousAt (x := t))
    exact he.continuousWithinAt
  have hB : ContinuousOn B (Icc 0 1) :=
    hG₂.norm.div hG.norm (fun t ht ↦ norm_ne_zero_iff.mpr (hNZ t ht))
  have hL : ContinuousOn L (Icc 0 1) :=
    (hG.inner (hG₂.mul continuousOn_const)).div (hG.norm.pow 2) (fun t ht ↦
      pow_ne_zero _ (norm_ne_zero_iff.mpr (hNZ t ht)))
  have hBi : IntervalIntegrable B volume 0 1 :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le zero_le_one] using hB)
  have hLi : IntervalIntegrable L volume 0 1 :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le zero_le_one] using hL)
  have hBn (t : ℝ) : 0≤B t := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hLog (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      HasDerivAt (fun v ↦ Real.log ‖g v‖) (L t) t :=
    hasDerivAt_log_norm_curve (hasDerivAt_complex_line (hA t ht).deriv.differentiableAt.hasDerivAt)
      (hNZ t ht)
  have hLB (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : L t≤‖h‖*B t := by
    have hgPos : 0<‖g t‖ := norm_pos_iff.mpr (hNZ t ht)
    calc
      L t ≤ (‖g t‖*‖g₂ t*h‖)/‖g t‖^2 :=
        div_le_div_of_nonneg_right (real_inner_le_norm _ _) (sq_nonneg _)
      _ = _ := by
        dsimp [B]
        rw [norm_mul]
        field_simp
  let M := ‖h‖*(∫ t in (0:ℝ)..1, B t)
  have hM : 0≤M :=
    mul_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg zero_le_one (fun t _ ↦ hBn t))
  have hVar (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      Real.log ‖g t‖-Real.log ‖g 0‖≤M := by
    have hSub : uIcc (0:ℝ) t⊆uIcc (0:ℝ) 1 := by
      rw [uIcc_of_le ht.1,uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl ht.2
    have hB₁ : IntervalIntegrable B volume 0 t := hBi.mono_set hSub
    have hB₂ : IntervalIntegrable B volume t 1 := hB₁.symm.trans hBi
    have hInt : (∫ u in (0:ℝ)..t, B u)≤∫ u in (0:ℝ)..1, B u := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hB₁ hB₂]
      exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht.2 (fun u _ ↦ hBn u))
    calc
      _ = ∫ u in (0:ℝ)..t, L u := (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu ↦ hLog u (by simpa only [uIcc_of_le zero_le_one] using hSub hu)) (hLi.mono_set hSub)).symm
      _ ≤ ∫ u in (0:ℝ)..t, ‖h‖*B u :=
        intervalIntegral.integral_mono_on ht.1 (hLi.mono_set hSub) (hB₁.const_mul ‖h‖)
          (fun u hu ↦ hLB u (by simpa only [uIcc_of_le zero_le_one] using hSub (by simpa only [uIcc_of_le ht.1] using hu)))
      _ = ‖h‖*(∫ u in (0:ℝ)..t, B u) := intervalIntegral.integral_const_mul _ _
      _ ≤ M := mul_le_mul_of_nonneg_left hInt (norm_nonneg _)
  have hBound (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ‖g t‖≤‖g 0‖*Real.exp M := by
    have hDen : 0<‖g 0‖ := norm_pos_iff.mpr (hNZ 0 h₀)
    have hNum : 0<‖g t‖ := norm_pos_iff.mpr (hNZ t ht)
    have hI := Real.exp_le_exp.mpr (hVar t ht)
    rw [Real.exp_sub,Real.exp_log hDen,Real.exp_log hNum] at hI
    exact (div_le_iff₀ hDen).mp hI |>.trans_eq (mul_comm _ _)
  have hDer (t : ℝ) (ht : t∈uIcc (0:ℝ) 1) :
      HasDerivAt (fun u ↦ f (γ u)) (g t*h) t :=
    hasDerivAt_complex_line (hA t (by simpa only [uIcc_of_le zero_le_one] using ht)).differentiableAt.hasDerivAt
  have hGC : ContinuousOn (fun t ↦ g t*h) (Icc (0:ℝ) 1) := hG.mul continuousOn_const
  have hGi : IntervalIntegrable (fun t ↦ g t*h) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le zero_le_one] using hGC)
  have hDiff : (∫ t in (0:ℝ)..1, g t*h) = f (x+h)-f x := by
    have hγ₀ : γ 0=x := by simp [γ]
    simpa only [hγ₁,hγ₀] using intervalIntegral.integral_eq_sub_of_hasDerivAt hDer hGi
  have hNorm : ‖f (x+h)-f x‖≤ ‖g 0‖*Real.exp M*‖h‖ := by
    rw [← hDiff]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    calc
      _ ≤ ∫ _ in (0:ℝ)..1, ‖g 0‖*Real.exp M*‖h‖ :=
        intervalIntegral.integral_mono_on zero_le_one hGi.norm (intervalIntegrable_const)
          (fun t ht ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hBound t ht) (norm_nonneg _))
      _ = _ := by simp
  have hnx : x+h≠x := fun he ↦ hh (add_left_cancel (show x+h=x+0 by simpa only [add_zero] using he))
  have hgPos : 0<‖g 0‖ := norm_pos_iff.mpr (hNZ 0 h₀)
  have hhPos : 0<‖h‖ := norm_pos_iff.mpr hh
  have hQ : ‖normalizedMeromorphicCompanion f x (x+h)‖≤Real.exp M := by
    rw [normalizedMeromorphicCompanion_of_ne hnx,add_sub_cancel_left,norm_div,norm_mul,← hg₀]
    exact (div_le_iff₀ (mul_pos hhPos hgPos)).mpr (hNorm.trans_eq (by ring))
  by_cases hQ₀ : normalizedMeromorphicCompanion f x (x+h)=0
  · simpa only [hQ₀,norm_zero,Real.log_zero] using hM
  · have hPos : 0<‖normalizedMeromorphicCompanion f x (x+h)‖ := norm_pos_iff.mpr hQ₀
    exact (Real.log_le_log hPos hQ).trans_eq (Real.log_exp _)

end NHBandPoisson
