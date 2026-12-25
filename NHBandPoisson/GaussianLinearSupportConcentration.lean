module

public import NHBandPoisson.GaussianSoftMaximum
public import NHBandPoisson.GinibreIntervalSupportLipschitz
public import NHBandPoisson.OpenPathSmoothClipCoordinate

/-! A bounded set of linear coefficients gives a dimension-independent
Gaussian concentration bound for its support function. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology InnerProductSpace

namespace NHBandPoisson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
private theorem tendsto_finiteSupportMaximum (A : Set E)
    (u : ℕ → A) (hu : DenseRange u) {R : ℝ} (hR : ∀ a∈A, ‖a‖≤R) (x : E) :
    let s (n : ℕ) := Finset.range (n+1)
    let hs (n : ℕ) : (s n).Nonempty := ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
    Tendsto (fun n ↦ (s n).sup' (hs n) (fun i ↦ ⟪x, (u i:E)⟫_ℝ)) atTop
      (𝓝 (ginibreLinearSupport A x)) := by
  intro s hs
  let f (n : ℕ) := (s n).sup' (hs n) (fun i ↦ ⟪x, (u i:E)⟫_ℝ)
  have hMono : Monotone f := fun i j hij ↦ Finset.sup'_mono (fun k ↦ ⟪x, (u k:E)⟫_ℝ)
    (Finset.range_mono (Nat.succ_le_succ hij)) (hs i)
  have hUp (n : ℕ) : f n≤ginibreLinearSupport A x := by
    apply Finset.sup'_le
    intro i _
    exact le_csSup (bddAbove_ginibreLinearSupport_values hR x)
      (Set.mem_image_of_mem _ (u i).property)
  have hB : BddAbove (Set.range f) := ⟨_,fun _ ⟨i,hi⟩ ↦ hi ▸ hUp i⟩
  have hEq : (⨆ n, f n)=ginibreLinearSupport A x := by
    refine le_antisymm (ciSup_le hUp) ?_
    apply csSup_le ⟨⟪x, (u 0:E)⟫_ℝ,Set.mem_image_of_mem _ (u 0).property⟩
    rintro _ ⟨a,ha,rfl⟩
    have hc : IsClosed {b : A | ⟪x, (b:E)⟫_ℝ≤(⨆ n, f n)} :=
      isClosed_le ((innerSL ℝ x).continuous.comp continuous_subtype_val) continuous_const
    have hi (i : ℕ) : ⟪x, (u i:E)⟫_ℝ≤(⨆ n, f n) :=
      (Finset.le_sup' (f:=fun j ↦ ⟪x, (u j:E)⟫_ℝ)
        (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans (le_ciSup hB i)
    exact hu.induction_on (p:=fun b : A ↦ ⟪x, (b:E)⟫_ℝ≤(⨆ n, f n)) ⟨a,ha⟩ hc hi
  rw [← hEq]
  exact tendsto_atTop_ciSup hMono hB

theorem integral_exp_centered_gaussian_linearSupport_le
    {μ : Measure E} [IsGaussian μ] (hμ : μ[id]=0)
    {C R : ℝ} (hC : 0≤C) (hR₀ : 0≤R)
    (hLin : ∀ L : E →L[ℝ] ℝ, Integrable (fun y ↦ Real.exp (L y)) μ ∧
      (∫ y, Real.exp (L y) ∂μ)≤Real.exp (C*‖L‖^2))
    {A : Set E} (hA : A.Nonempty) (hR : ∀ a∈A, ‖a‖≤R) (t : ℝ) :
    let F := ginibreLinearSupport A
    (∫ x, Real.exp (t*(F x-∫ y, F y ∂μ)) ∂μ)≤Real.exp (C*(Real.pi/2*t)^2*R^2) := by
  intro F
  have : Nonempty A := hA.to_subtype
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq A
  let L (i : ℕ) := innerSL ℝ (u i:E)
  let s (n : ℕ) := Finset.range (n+1)
  let hs (n : ℕ) : (s n).Nonempty := ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
  let temp (n : ℕ) := ((n:ℝ)+1)^2
  let a (n : ℕ) := (n:ℝ)+1
  let P (n : ℕ) := gaussianSoftMaximum (s n) L (temp n)
  let f (n : ℕ) := openPathSmoothClipCoordinate (a n) ∘ P n
  let M (n : ℕ) (x : E) := (s n).sup' (hs n) (fun i ↦ L i x)
  have htemp (n : ℕ) : 0<temp n := by unfold temp; positivity
  have ha (n : ℕ) : 0<a n := by unfold a; positivity
  have hL (i : ℕ) : ‖L i‖≤R := by
    apply (ContinuousLinearMap.opNorm_le_bound _ hR₀ _)
    intro x
    have h := abs_real_inner_le_norm (u i:E) x
    rw [Real.norm_eq_abs]
    exact h.trans (mul_le_mul_of_nonneg_right (hR (u i:E) (u i).property) (norm_nonneg _))
  have hLow (n : ℕ) (x : E) : M n x≤P n x :=
    sup'_le_gaussianSoftMaximum (s n) (hs n) L (htemp n) x
  have hHigh (n : ℕ) (x : E) : P n x≤M n x+(a n)⁻¹ := by
    refine (gaussianSoftMaximum_le_sup'_add (s n) (hs n) L (htemp n) x).trans ?_
    apply add_le_add (show M n x≤M n x from le_rfl)
    have hN : ((s n).card:ℝ)=a n := by simp [s,a]
    rw [hN]
    apply (div_le_iff₀ (htemp n)).mpr
    have hEq : (a n)⁻¹*temp n=a n := by
      change (a n)⁻¹*(a n)^2=a n
      rw [pow_two,← mul_assoc,inv_mul_cancel₀ (ha n).ne',one_mul]
    rw [hEq]
    linarith only [Real.log_le_sub_one_of_pos (ha n)]
  have hGrowth (n : ℕ) (x : E) : |P n x|≤1+R*‖x‖ := by
    have hPoint (i : ℕ) : |L i x|≤R*‖x‖ := by
      rw [← Real.norm_eq_abs]
      exact ((L i).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hL i) (norm_nonneg _))
    have hMax : M n x≤R*‖x‖ :=
      Finset.sup'_le _ _ fun i _ ↦ (le_abs_self _).trans (hPoint i)
    have hMin : -(R*‖x‖)≤M n x :=
      ((abs_le.mp (hPoint 0)).1).trans (Finset.le_sup' (f:=fun i ↦ L i x)
        (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
    have hInv : (a n)⁻¹≤1 := inv_le_one_of_one_le₀ (by unfold a; linarith [Nat.cast_nonneg (α:=ℝ) n])
    exact abs_le.mpr ⟨by linarith only [hMin,hLow n x],by linarith only [hMax,hHigh n x,hInv]⟩
  have hCont (n : ℕ) : ContDiff ℝ 1 (P n) := contDiff_gaussianSoftMaximum (s n) (hs n) L _
  have hSmooth (n : ℕ) : ContDiff ℝ 1 (f n) :=
    (contDiff_openPathSmoothClipCoordinate _).comp (hCont n)
  have hGrad (n : ℕ) (x : E) : ‖fderiv ℝ (f n) x‖≤R := by
    unfold f
    rw [fderiv_comp x
      ((contDiff_openPathSmoothClipCoordinate (a n)).differentiable (by norm_num) _)
      ((hCont n).differentiable (by norm_num) x)]
    have hClip : ‖fderiv ℝ (openPathSmoothClipCoordinate (a n)) (P n x)‖≤1 := by
      rw [← norm_deriv_eq_norm_fderiv,Real.norm_eq_abs]
      exact abs_deriv_openPathSmoothClipCoordinate_le (ha n) _
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul hClip (norm_fderiv_gaussianSoftMaximum_le (s n) (hs n) L (htemp n)
        (fun i _ ↦ hL i) x) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hAbs (n : ℕ) (x : E) := abs_openPathSmoothClipCoordinate_le (ha n) (P n x)
  have hLim (x : E) : Tendsto (fun n ↦ f n x) atTop (𝓝 (F x)) := by
    have hM : Tendsto (fun n ↦ M n x) atTop (𝓝 (F x)) := by
      have h := tendsto_finiteSupportMaximum A u hu hR x
      dsimp only at h
      simpa only [M,s,L,innerSL_apply_apply,real_inner_comm] using h
    have hAt : Tendsto a atTop atTop :=
      tendsto_atTop_mono (fun n ↦ show (n:ℝ)≤a n by unfold a; linarith) tendsto_natCast_atTop_atTop
    have hInv : Tendsto (fun n ↦ (a n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hAt
    have hP : Tendsto (fun n ↦ P n x) atTop (𝓝 (F x)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hM (by simpa only [add_zero] using hM.add hInv)
        (fun n ↦ hLow n x) (fun n ↦ hHigh n x)
    apply hP.congr'
    filter_upwards [hAt.eventually_ge_atTop (1+R*‖x‖)] with n hn
    exact (openPathSmoothClipCoordinate_eq ((hGrowth n x).trans hn)).symm
  exact integral_exp_centered_gaussian_le_of_smooth_limit hμ hC hR₀ hLin f F hSmooth
    (fun n ↦ ⟨2*a n,fun x ↦ (hAbs n x).trans (min_le_right _ _)⟩) hGrad
    (fun n x ↦ ((hAbs n x).trans (min_le_left _ _)).trans (hGrowth n x)) hLim t

end NHBandPoisson
