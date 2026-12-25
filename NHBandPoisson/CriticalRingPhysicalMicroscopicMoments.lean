module

public import NHBandPoisson.RingWindowPhysicalGridSiteMean
public import NHBandPoisson.CriticalRingFiniteSquareRootMassIncrement

/-! Uniform physical moments used to remove site-mass clipping and
control the large-log-increment part of the geometric deficit. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem exists_eventually_integral_ringWindowPhysicalBlockMass_site_sq_le
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*(r n)^2 ≤ B)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n)) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ (left : Bool) (j : Fin (k n+1)),
      let ν := (ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) left (U n) :
        Measure (Fin (k n+1) → ℝ))
      Integrable (fun x ↦ (x j)^2) ν ∧ (∫ x, (x j)^2 ∂ν) ≤ C := by
  obtain ⟨C,hC,hNorm⟩ := exists_eventually_integral_ringWindowGridJointMoment_le
    m k hk hK hWidth hA hB hUpper r hr hr' hRadius U hU hSub hCount 2 0 0
  refine ⟨C,hC,?_⟩
  filter_upwards [hNorm,hCount] with n hn hPos left j ν
  let L := k n+1
  let μ := (ringWindowScaledMassProbability (W := m n+2) (k n) left (U n) : Measure C(unitInterval, ℝ))
  let E (f : C(unitInterval, ℝ)) (i : Fin L) := f (quadraticRingSiteTime i)
  let F (x : Fin L → ℝ) := (x j)^2
  let G (f : C(unitInterval, ℝ)) := ‖f‖^2
  have hE : Measurable E := (continuous_pi fun _ ↦ continuous_eval_const _).measurable
  have hF : Continuous F := (continuous_apply j).fun_pow 2
  have hMap : μ.map E = ν := congrArg ProbabilityMeasure.toMeasure
    (ringWindowScaledMassProbability_map_siteEval_eq_physical (m n) (k n) (hk n) left (hU n)
      (fun z hz ↦ (hSub n z hz).trans (hr' n)) hPos)
  have hFn : ringBlockMassJointMomentReadout L 2 0 0 = G := by
    funext f
    simp only [ringBlockMassJointMomentReadout,G,pow_zero,mul_one]
  have hGB : Integrable G μ ∧ (∫ f, G f ∂μ) ≤ C := by
    have h := hn left
    change Integrable (ringBlockMassJointMomentReadout L 2 0 0) μ ∧
      (∫ f, ringBlockMassJointMomentReadout L 2 0 0 f ∂μ) ≤ C at h
    rwa [hFn] at h
  have hLe (f : C(unitInterval, ℝ)) : F (E f) ≤ G f := by
    have h := f.norm_coe_le_norm (quadraticRingSiteTime j)
    rw [Real.norm_eq_abs] at h
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h 2)
  have hI : Integrable (F ∘ E) μ := by
    apply hGB.1.mono' (hF.measurable.comp hE).aestronglyMeasurable
    exact ae_of_all _ fun f ↦ by
      change ‖F (E f)‖ ≤ G f
      rw [Real.norm_of_nonneg (show 0 ≤ F (E f) from sq_nonneg _)]
      exact hLe f
  refine ⟨hMap ▸ (integrable_map_measure hF.aestronglyMeasurable hE.aemeasurable).mpr hI,?_⟩
  change (∫ x, F x ∂ν) ≤ C
  rw [← hMap,integral_map hE.aemeasurable hF.aestronglyMeasurable]
  exact (integral_mono hI hGB.1 hLe).trans hGB.2

theorem exists_eventually_integral_ringWindowPhysicalScaledSqrtEdge_sq_le
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A B : ℝ} (hA₀ : 0 < A₀) (hA : 0 < A) (hB : 0 ≤ B)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*(r n)^2 ≤ B)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n)) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ left : Bool,
      let ν := (ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) left (U n) :
        Measure (Fin (k n+1) → ℝ))
      let R (x : Fin (k n+1) → ℝ) :=
        ((m n+2:ℕ):ℝ)*(Real.sqrt (x 1)-Real.sqrt (x 0))^2
      Integrable (fun x ↦ (R x)^2) ν ∧ (∫ x, (R x)^2 ∂ν) ≤ C := by
  obtain ⟨C,hC,hPow⟩ := exists_eventually_integral_ringAdjacentSqrtMassSq_pow_window_le
    m k hk hK hWidth hA hB hUpper r hr hr' hRadius U hU hSub hCount 2 (by decide)
  refine ⟨(A₀⁻¹)^2*C,by positivity,?_⟩
  filter_upwards [hPow,hCount,hLower] with n hn hPos hRatio left ν R
  let L := k n+1
  let W : ℝ := (m n+2:ℕ)
  let μ := (ringWindowScaledMassProbability (W := m n+2) (k n) left (U n) : Measure C(unitInterval, ℝ))
  let E (f : C(unitInterval, ℝ)) (i : Fin L) := f (quadraticRingSiteTime i)
  let F (x : Fin L → ℝ) := (R x)^2
  let G (f : C(unitInterval, ℝ)) := (ringAdjacentSqrtMassSq (k n) f)^2
  let a := W/(L:ℝ)
  have hE : Measurable E := (continuous_pi fun _ ↦ continuous_eval_const _).measurable
  have hF : Continuous F := ((((Real.continuous_sqrt.comp (continuous_apply (1:Fin L))).sub
    (Real.continuous_sqrt.comp (continuous_apply (0:Fin L)))).fun_pow 2).const_mul W).fun_pow 2
  have hMap : μ.map E = ν := congrArg ProbabilityMeasure.toMeasure
    (ringWindowScaledMassProbability_map_siteEval_eq_physical (m n) (k n) (hk n) left (hU n)
      (fun z hz ↦ (hSub n z hz).trans (hr' n)) hPos)
  have ha : 0 < a := by dsimp [a,W,L]; positivity
  have hL : (L:ℝ) ≠ 0 := by dsimp [L]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  have haB : a ≤ A₀⁻¹ := by
    have h := inv_anti₀ hA₀ hRatio
    simpa only [inv_div] using h
  have hEq (f : C(unitInterval, ℝ)) : F (E f) = a^2*G f := by
    dsimp only [F,R,E,a,G,ringAdjacentSqrtMassSq]
    change (W*(Real.sqrt (E f 1)-Real.sqrt (E f 0))^2)^2 =
      (W/(L:ℝ))^2*((L:ℝ)*(Real.sqrt (E f 1)-Real.sqrt (E f 0))^2)^2
    field_simp [hL]
  have hI : Integrable (F ∘ E) μ := by
    have h : Integrable (fun f ↦ a^2*G f) μ := (hn left).1.const_mul _
    exact h.congr (ae_of_all _ fun f ↦ (hEq f).symm)
  refine ⟨hMap ▸ (integrable_map_measure hF.aestronglyMeasurable hE.aemeasurable).mpr hI,?_⟩
  change (∫ x, F x ∂ν) ≤ _
  rw [← hMap,integral_map hE.aemeasurable hF.aestronglyMeasurable]
  simp_rw [hEq]
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (hn left).2 (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le haB 2) hC.le)

end NHBandPoisson
