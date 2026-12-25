module

public import NHBandPoisson.CrossoverSchurPinBulkMeasure
public import NHBandPoisson.CrossoverSchurPinJointMass
public import NHBandPoisson.CrossoverSourcePositiveTrueShiftedTests

/-! Pointwise tested densities at a moving bulk center. The finite
normalization is that of the actual positive frame. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
local notation "X" => (C(unitInterval,Fin 2→ℝ) × C(unitInterval,Fin 2→Fin 2→ℂ))
local notation "H[" l "]" => (GinibreHermitianComponent 2 → RingIncrements (l+1))

def crossoverSchurPinBulkTrueTestDensity (l W : ℕ) (a z : ℂ) (φ : ℂ × X → ℝ) (v : ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (φ (v,crossoverClosedTangentStatePath 2 l x)) *
    ENNReal.ofReal (Real.exp (crossoverSourcePositiveShiftedExponent W a !![z,v;0,-z] x))
    ∂ginibreFrameNormalizedTrueTangentMeasure 1 l W (‖a‖^2)

theorem measurable_crossoverSchurPinBulkTrueTestDensity (l W : ℕ) (a z : ℂ) (φ : ℂ × X → ℝ) (hφ : Measurable φ) :
    Measurable (crossoverSchurPinBulkTrueTestDensity l W a z φ) := by
  let μ := ginibreFrameNormalizedTrueTangentMeasure 1 l W (‖a‖^2)
  let _ : IsFiniteMeasure μ := ⟨(ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _).trans_lt ENNReal.one_lt_top⟩
  have h := Measurable.comp (g:=fun p : M × H[l] ↦ ENNReal.ofReal (Real.exp (crossoverSourcePositiveShiftedExponent W a p.1 p.2)))
    (f:=fun p : ℂ × H[l] ↦ ((!![z,p.1;0,-z]:M),p.2)) (measurable_crossoverSchurPinBulkWeight l W a)
    (((continuous_crossoverSchurPinUpperMarks z (-z)).measurable.comp measurable_fst).prodMk measurable_snd)
  have hZ : Measurable (fun p : ℂ × H[l] ↦ φ (p.1,crossoverClosedTangentStatePath 2 l p.2)) :=
    hφ.comp (measurable_fst.prodMk ((measurable_crossoverClosedTangentStatePath _ _).comp measurable_snd))
  exact (hZ.ennreal_ofReal.mul h).lintegral_prod_right' (ν:=μ)

theorem crossoverSourcePositiveShiftedExponent_upper_all {l W : ℕ} (a : ℂ) (T : M) (x : H[l]) :
    crossoverSourcePositiveShiftedExponent W a T x ≤ (W:ℝ)*‖a‖^2*(6*(l+1:ℝ)) := by
  have hI : ginibreRingPhysicalSchurCost x 1 ≤ 6*(l+1:ℝ) := by
    rw [← sum_crossoverSourcePositivePhysicalSiteCost x 1]
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ crossoverSourcePositiveSiteCost_one_le
      (finRotate (l+1)) (crossoverSourcePositivePhysicalUnits x) i)
    simpa only [Fintype.card_fin,Nat.cast_one,Nat.cast_ofNat,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,Nat.cast_add] using h.trans_eq (by simp; ring)
  have h₁ := mul_le_mul_of_nonneg_left hI (mul_nonneg (Nat.cast_nonneg W) (sq_nonneg ‖a‖))
  let C := a • (1:M)+((crossoverSchurPinMicroScale l W:ℝ):ℂ) • T
  have h₂ := mul_nonneg (Nat.cast_nonneg W : 0≤(W:ℝ)) (ginibreRingPhysicalSchurCost_nonneg x C)
  change -(W:ℝ)*(ginibreRingPhysicalSchurCost x C-‖a‖^2*ginibreRingPhysicalSchurCost x 1) ≤ _
  linarith only [h₁,h₂]

theorem crossoverSchurPinBulkTrueDensity_ne_top (l W : ℕ) (a z v : ℂ) :
    crossoverSchurPinBulkTrueDensity l W a z v ≠ ⊤ := by
  let μ := ginibreFrameNormalizedTrueTangentMeasure 1 l W (‖a‖^2)
  let K := ENNReal.ofReal (Real.exp ((W:ℝ)*‖a‖^2*(6*(l+1:ℝ))))
  have h : crossoverSchurPinBulkTrueDensity l W a z v ≤ ∫⁻ _, K ∂μ :=
    lintegral_mono (fun x ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (crossoverSourcePositiveShiftedExponent_upper_all a _ x)))
  rw [lintegral_const] at h
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ((ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _).trans_lt ENNReal.one_lt_top).ne) h

theorem exists_tendsto_crossoverSchurPinBulkTrueTestDensity
    (a : ℕ → ℂ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hδ : 0<δ) (hδ' : δ≤1)
    (hBulk : ∀ n, ‖a n‖^2≤1-δ) (hQL : Tendsto (fun n ↦ ‖a n‖^2) atTop (𝓝 q₀))
    (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop) (hW : ∀ n, 0<W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let q n := ‖a n‖^2
    let hFin n := ginibreFrameQuadraticTangentMeasure_mass_lt_top 1 (l n) hδ hδ' (sq_nonneg _) (hBulk n)
      (by exact_mod_cast hW n : 0<(W n:ℝ))
    let P n := (crossoverQuadraticFrameArrayMeasure 1 (l n) (q n) (W n) (hFin n)).normalize
    let Y n := crossoverClosedTangentStatePath 2 (l n)
    ∃ Q : ProbabilityMeasure X, Tendsto (fun n ↦ (P n).map (Y n)) atTop (𝓝 Q) ∧
      ∀ (z v : ℂ) (φ : ℂ × X → ℝ), Continuous φ → (∀ p, 0≤φ p) → (∀ p, φ p≤1) →
      Tendsto (fun n ↦ crossoverSchurPinBulkTrueTestDensity (l n) (W n) (a n) z φ v) atTop
        (𝓝 (crossoverSchurPinLimitTestDensity Q z (-z) φ v)) := by
  intro q hFin P Y
  obtain ⟨σ,Q,hσ,hQ,hDenTest⟩ := exists_tendsto_crossoverPositiveTrueLikelihoodTests_and_reference_with_variance
    1 q hq₀ (le_of_tendsto hQL (.of_forall hBulk)) hδ hδ' (fun _ ↦ sq_nonneg _) hBulk hQL l hL W hW hWide hτ hRatio hFin
  refine ⟨Q,hQ,?_⟩
  intro z v φ hφ h₀ h₁
  let T : M := !![z,v;0,-z]
  have ht : T.trace=0 := by simp [T,Matrix.trace,Fin.sum_univ_two]
  have htri : T.IsUpperTriangular := by intro i j h; fin_cases i <;> fin_cases j <;> first | contradiction | rfl
  obtain ⟨σ',Q',hh,hQ',hNumTest⟩ := exists_tendsto_crossoverPositiveTrueShiftedSourceTests 1 a hq₀ hδ hδ'
    hBulk hQL l W hL hW hWide hτ hRatio hFin T ht htri
  obtain rfl := tendsto_nhds_unique hQ' hQ
  have heq : σ'=σ := NNReal.eq (hh.trans hσ.symm)
  subst σ'
  let c := Real.exp (τ*(-crossoverStationaryQuarticMean 1 q₀+(σ:ℝ)/2))
  have hc : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  let L n (x : H[l n]) := Real.exp (-(W n:ℝ)*ginibreFrameExactClosedRemainder (q n) x)
  let E n (x : H[l n]) := Real.exp (crossoverSourcePositiveShiftedExponent (W n) (a n) T x)
  let b x := Real.exp (-crossoverSourcePositiveContinuumCost T x)
  let g (x : X) := φ (v,x)
  have hg : Continuous g := hφ.comp (continuous_const.prodMk continuous_id)
  let ψ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ ((g x:ℝ):ℂ)) (Complex.continuous_ofReal.comp hg) 1
    (fun x ↦ by rw [Complex.norm_real,Real.norm_of_nonneg (h₀ (v,x))]; exact h₁ (v,x))
  let M₀ := ∫ x, b x*g x ∂(Q':Measure X)
  let μ n := ginibreFrameNormalizedTrueTangentMeasure 1 (l n) (W n) (q n)
  have hden : Tendsto (fun n ↦ ((∫ x, L n x ∂(P n:Measure H[l n]) : ℝ):ℂ)) atTop (𝓝 (c:ℂ)) := by
    simpa only [L,c,BoundedContinuousFunction.const_apply,mul_one,integral_complex_ofReal,integral_const,
      probReal_univ,one_smul] using hDenTest (BoundedContinuousFunction.const X (1:ℂ))
  have hnum : Tendsto (fun n ↦ ∫ x, (L n x:ℂ)*((E n x*g (Y n x):ℝ):ℂ) ∂(P n:Measure H[l n])) atTop
      (𝓝 ((c:ℂ)*(M₀:ℂ))) := by
    have h := hNumTest ψ
    change Tendsto (fun n ↦ ∫ x, ((L n x*E n x:ℝ):ℂ)*(g (Y n x):ℂ) ∂(P n:Measure H[l n])) atTop
      (𝓝 ((c:ℂ)*∫ x, (b x:ℂ)*(g x:ℂ) ∂(Q':Measure X))) at h
    simpa only [Complex.ofReal_mul,mul_assoc,← integral_complex_ofReal,← Complex.ofReal_mul,M₀] using h
  have hcvg : Tendsto (fun n ↦ ∫ x, ((E n x*g (Y n x):ℝ):ℂ) ∂μ n) atTop (𝓝 (M₀:ℂ)) := by
    have h := hnum.div hden hc
    rw [mul_div_cancel_left₀ _ hc] at h
    apply h.congr'
    filter_upwards [hden.eventually_ne hc] with n hn
    have hi : Integrable (L n) (P n:Measure H[l n]) := by
      by_contra hi
      exact hn (by rw [integral_undef hi,Complex.ofReal_zero])
    exact (integral_ginibreFrameNormalizedTrueTangentMeasure_eq_ratio (hFin n) _ hi).symm
  have hreal := Complex.continuous_re.continuousAt.tendsto.comp hcvg
  simp only [Function.comp_def,integral_complex_ofReal,Complex.ofReal_re] at hreal
  have lim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  have hib : Integrable (fun x ↦ b x*g x) (Q':Measure X) := by
    apply Integrable.of_bound (C:=1) (((continuous_crossoverSourcePositiveContinuumCost T).neg.rexp.mul hg).measurable.aestronglyMeasurable)
    apply ae_of_all
    intro x
    change ‖b x*g x‖ ≤ 1
    rw [Real.norm_of_nonneg (mul_nonneg (show 0≤b x from Real.exp_nonneg _) (show 0≤g x from h₀ _))]
    exact (mul_le_of_le_one_right (Real.exp_nonneg _) (h₁ _)).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (crossoverSourcePositiveContinuumCost_nonneg T x)))
  have hZ : ENNReal.ofReal M₀ = crossoverSchurPinLimitTestDensity Q' z (-z) φ v := by
    rw [show M₀ = _ from rfl,ofReal_integral_eq_lintegral_ofReal hib (ae_of_all _ fun x ↦ mul_nonneg (Real.exp_nonneg _) (h₀ _))]
    exact lintegral_congr (fun x ↦ by rw [mul_comm (b x),ENNReal.ofReal_mul (h₀ _)])
  rw [hZ] at lim
  apply lim.congr
  intro n
  let _ : IsFiniteMeasure (μ n) := ⟨(ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _).trans_lt ENNReal.one_lt_top⟩
  have hM := (measurable_crossoverSourcePositiveShiftedExponent (l:=l n) (W n) (a n) T ht).exp
  have hi : Integrable (fun x ↦ E n x*g (Y n x)) (μ n) := by
    apply Integrable.of_bound (C:=Real.exp ((W n:ℝ)*‖a n‖^2*(6*(l n+1:ℝ))))
      ((hM.mul (hg.measurable.comp (measurable_crossoverClosedTangentStatePath _ _))).aestronglyMeasurable)
    apply ae_of_all
    intro x
    change ‖E n x*g (Y n x)‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (show 0≤E n x from Real.exp_nonneg _) (show 0≤g (Y n x) from h₀ _))]
    exact (mul_le_of_le_one_right (Real.exp_nonneg _) (h₁ _)).trans
      (Real.exp_le_exp.mpr (crossoverSourcePositiveShiftedExponent_upper_all (a n) T x))
  change ENNReal.ofReal (∫ x, E n x*g (Y n x) ∂μ n) = _
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x ↦ mul_nonneg (Real.exp_nonneg _) (h₀ _))]
  exact lintegral_congr (fun x ↦ by rw [mul_comm (E n x),ENNReal.ofReal_mul (h₀ _)])

end NHBandPoisson
