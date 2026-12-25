module

public import NHBandPoisson.VanishingLipschitzDerivative
public import NHBandPoisson.IndependentDensityShiftDerivative
public import Mathlib.Probability.CDF

/-! The density derivatives vanish at infinity and on the negative
half-line for a nonnegative law with bounded Lipschitz derivatives. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval Topology

namespace NHBandPoisson

theorem derivative_eq_zero_on_Iio {f g : ℝ → ℝ} {b : ℝ}
    (hf : ∀ x < b, f x = 0) (hD : ∀ x, HasDerivAt f (g x) x)
    (x : ℝ) (hx : x < b) : g x = 0 := by
  have h : HasDerivAt f 0 x := by
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    exact hf y hy
  exact (hD x).unique h

theorem eq_zero_on_Iic_of_continuous_of_eq_zero_on_Iio
    {f : ℝ → ℝ} (hC : Continuous f) (h : ∀ x < (0:ℝ), f x = 0) :
    ∀ x ≤ (0:ℝ), f x = 0 := by
  have hClosed : IsClosed {x : ℝ | f x = 0} := isClosed_eq hC continuous_const
  have hSub : Iio (0:ℝ) ⊆ {x : ℝ | f x = 0} := fun x hx ↦ h x hx
  have h' := closure_minimal hSub hClosed
  rw [closure_Iio] at h'
  exact fun x hx ↦ h' hx

theorem eq_of_tail_density_derivatives
    {P : Measure ℝ} {g D H J g' D' H' J' : ℝ → ℝ}
    (hD : ∀ t, HasDerivAt g (D t) t) (hH : ∀ t, HasDerivAt D (H t) t)
    (hJ : ∀ t, HasDerivAt H (J t) t)
    (hD' : ∀ t, HasDerivAt g' (D' t) t) (hH' : ∀ t, HasDerivAt D' (H' t) t)
    (hJ' : ∀ t, HasDerivAt H' (J' t) t)
    (hTail : ∀ s t : ℝ, P.real (Ioi s)-P.real (Ioi t) = ∫ u in s..t, g u)
    (hTail' : ∀ s t : ℝ, P.real (Ioi s)-P.real (Ioi t) = ∫ u in s..t, g' u) :
    g = g' ∧ D = D' ∧ H = H' ∧ J = J' := by
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hD t).continuousAt
  have hg' : Continuous g' := continuous_iff_continuousAt.mpr fun t ↦ (hD' t).continuousAt
  have he : g = g' := by
    funext t
    exact (hasDerivAt_cdf_of_tail_integral hg hTail t).unique
      (hasDerivAt_cdf_of_tail_integral hg' hTail' t)
  subst g'
  have heD : D = D' := funext fun t ↦ (hD t).unique (hD' t)
  subst D'
  have heH : H = H' := funext fun t ↦ (hH t).unique (hH' t)
  subst H'
  exact ⟨rfl,rfl,rfl,funext fun t ↦ (hJ t).unique (hJ' t)⟩

theorem probability_tail_density_and_derivatives_behavior
    {P : Measure ℝ} [IsProbabilityMeasure P] (hP : ∀ᵐ x ∂P, 0 ≤ x)
    {g D H J : ℝ → ℝ} {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hD : ∀ t, HasDerivAt g (D t) t) (hH : ∀ t, HasDerivAt D (H t) t)
    (hJ : ∀ t, HasDerivAt H (J t) t) (hDB : ∀ t, |D t| ≤ M)
    (hLip : ∀ s t, |D s-D t| ≤ K*|s-t| ∧ |H s-H t| ≤ K*|s-t| ∧ |J s-J t| ≤ K*|s-t|)
    (hTail : ∀ s t : ℝ, P.real (Ioi s)-P.real (Ioi t) = ∫ u in s..t, g u) :
    (∀ t ≤ (0:ℝ), g t = 0 ∧ D t = 0 ∧ H t = 0 ∧ J t = 0) ∧
      Tendsto g atTop (𝓝 0) ∧ Tendsto D atTop (𝓝 0) ∧ Tendsto H atTop (𝓝 0) ∧ Tendsto J atTop (𝓝 0) := by
  let F := cdf P
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hD t).continuousAt
  have hDc : Continuous D := continuous_iff_continuousAt.mpr fun t ↦ (hH t).continuousAt
  have hHc : Continuous H := continuous_iff_continuousAt.mpr fun t ↦ (hJ t).continuousAt
  have hJc : Continuous J := by
    apply LipschitzWith.continuous (K := K.toNNReal)
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.coe_toNNReal _ hK,Real.dist_eq,Real.dist_eq]
    exact (hLip s t).2.2
  have hF (t : ℝ) : HasDerivAt F (g t) t := by
    refine (hasDerivAt_cdf_of_tail_integral hg hTail t).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ ?_)
    unfold F
    rw [cdf_eq_real,← compl_Ioi,measureReal_compl measurableSet_Ioi,probReal_univ]
  have hNF (t : ℝ) (ht : t < 0) : F t = 0 := by
    have hn : ∀ᵐ x ∂P, x ∉ Iic t :=
      hP.mono fun _ hx ↦ not_le.mpr (ht.trans_le hx)
    unfold F
    have hz : P (Iic t) = 0 := by simpa only [not_not,setOf_mem_eq] using ae_iff.mp hn
    rw [cdf_eq_real,measureReal_def,hz,ENNReal.toReal_zero]
  have h₁ := derivative_eq_zero_on_Iio hNF hF
  have h₂ := derivative_eq_zero_on_Iio h₁ hD
  have h₃ := derivative_eq_zero_on_Iio h₂ hH
  have h₄ := derivative_eq_zero_on_Iio h₃ hJ
  have hZero (t : ℝ) (ht : t ≤ 0) : D t = 0 ∧ H t = 0 ∧ J t = 0 :=
    ⟨eq_zero_on_Iic_of_continuous_of_eq_zero_on_Iio hDc h₂ t ht,
      eq_zero_on_Iic_of_continuous_of_eq_zero_on_Iio hHc h₃ t ht,
      eq_zero_on_Iic_of_continuous_of_eq_zero_on_Iio hJc h₄ t ht⟩
  have hGL (s t : ℝ) : |g s-g t| ≤ M*|s-t| := by
    have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := M) (fun x _ ↦ (hD x).hasDerivWithinAt)
      (fun x _ ↦ by rw [Real.norm_eq_abs]; exact hDB x) (mem_univ t) (mem_univ s)
    simpa only [Real.norm_eq_abs] using h
  have hShift (d : ℝ) : Tendsto (fun x : ℝ ↦ x+d) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hG₀ := tendsto_zero_of_lipschitz_derivative_of_tendsto hM hShift
    (tendsto_cdf_atTop P) hF hGL
  have hD₀ := tendsto_zero_of_lipschitz_derivative_of_tendsto hK hShift hG₀ hD (fun s t ↦ (hLip s t).1)
  have hH₀ := tendsto_zero_of_lipschitz_derivative_of_tendsto hK hShift hD₀ hH (fun s t ↦ (hLip s t).2.1)
  have hJ₀ := tendsto_zero_of_lipschitz_derivative_of_tendsto hK hShift hH₀ hJ (fun s t ↦ (hLip s t).2.2)
  exact ⟨fun t ht ↦ ⟨eq_zero_on_Iic_of_continuous_of_eq_zero_on_Iio hg h₁ t ht,hZero t ht⟩,
    hG₀,hD₀,hH₀,hJ₀⟩

theorem probability_tail_density_derivatives_behavior
    {P : Measure ℝ} [IsProbabilityMeasure P] (hP : ∀ᵐ x ∂P, 0 ≤ x)
    {g D H J : ℝ → ℝ} {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hD : ∀ t, HasDerivAt g (D t) t) (hH : ∀ t, HasDerivAt D (H t) t)
    (hJ : ∀ t, HasDerivAt H (J t) t) (hDB : ∀ t, |D t| ≤ M)
    (hLip : ∀ s t, |D s-D t| ≤ K*|s-t| ∧ |H s-H t| ≤ K*|s-t| ∧ |J s-J t| ≤ K*|s-t|)
    (hTail : ∀ s t : ℝ, P.real (Ioi s)-P.real (Ioi t) = ∫ u in s..t, g u) :
    (∀ t ≤ (0:ℝ), D t = 0 ∧ H t = 0 ∧ J t = 0) ∧
      Tendsto D atTop (𝓝 0) ∧ Tendsto H atTop (𝓝 0) ∧ Tendsto J atTop (𝓝 0) := by
  obtain ⟨hZero,_,hD₀,hH₀,hJ₀⟩ :=
    probability_tail_density_and_derivatives_behavior hP hM hK hD hH hJ hDB hLip hTail
  exact ⟨fun t ht ↦ (hZero t ht).2,hD₀,hH₀,hJ₀⟩

end NHBandPoisson
