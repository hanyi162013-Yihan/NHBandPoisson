module

public import CrossoverArcPoissonDiskRate
public import NHBandPoisson.SquareMomentComparison

/-! The large disk count controls the conditional intensity and its
window masses in the independently shifted arc comparison. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

/-- The two conditional intensity estimates for a single shifted arc.
Here the second moment is that of the conditional mean window count. -/
theorem eventually_integral_crossoverArcPoissonDiskShiftIntensity_moments
    {T : ℝ} (hT : 3≤T) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 (2*T/3)))
    (d : unitInterval) (hd : 0<(d:ℝ)) (hCount : (d:ℝ)⁻¹≤2*T) (a : ∀ n,Fin (l n+1)→ℂ)
    {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B) {D : Set ℂ} (hD : IsCompact D) :
    ∀ᶠ n in atTop,
      let f (X : BandMatrix (1+k n) (l n+1)) (u : ℂ) := crossoverRingArcDiskShiftIntensity
        (crossoverArcDiscreteInterval (l n) d) (a n) (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ)
        (T^10) d (X,u)
      let c := (d:ℝ)/Real.pi
      (∫ X,(∫ u in D,|f X u-c|) ∂matrixLaw (1+k n) (l n+1))≤volume.real D*c*Real.sqrt 229*T⁻¹ ∧
      (∫ X,(∫ u in D,f X u)^2 ∂matrixLaw (1+k n) (l n+1))≤
        (volume.real D)^2*c^2*(2+458*(T⁻¹)^2) := by
  let m := T^10
  let c := (d:ℝ)/Real.pi
  let Q := 229*(T⁻¹)^2
  have hT₀ : 0<T := by linarith
  have hm : 0 < m := by unfold m; positivity
  have hc : 0≤c := by unfold c; positivity
  obtain ⟨R,hR⟩ := hD.isBounded.exists_norm_le
  let R₀ := max R 0/m
  have hR₀ : 0≤R₀ := div_nonneg (le_max_right _ _) hm.le
  have hSup (u : ℂ) (hu : u∈D) : ‖u/(m:ℂ)‖≤R₀ := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hm.le]
    exact div_le_div_of_nonneg_right ((hR u hu).trans (le_max_left _ _)) hm.le
  filter_upwards [eventually_integral_crossoverArcPoissonScaledDiskMassSquared_uniform_centers hT l k hl hk
    hLen hRatio d hd hCount a hB ha hR₀] with n hn
  let I := BandMatrix (1+k n) (l n+1)
  let μ := matrixLaw (1+k n) (l n+1)
  let ν := (volume : Measure ℂ).restrict D
  let A := crossoverArcDiscreteInterval (l n) d
  let ε : ℂ := crossoverArcIntervalMicroscopicScale (l n) (k n)
  let f (X : I) (u : ℂ) := crossoverRingArcDiskShiftIntensity A (a n) ε m d (X,u)
  let F (p : I × ℂ) := f p.1 p.2
  let G (p : I × ℂ) := F p-c
  let K := (((1+k n)*A.card:ℕ):ℝ)/(Real.pi*m^2)
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact hD.measure_lt_top⟩
  have hVol : ν.real univ=volume.real D := by simp [ν,measureReal_def]
  have hProdVol : (μ.prod ν).real univ=volume.real D := by
    rw [measureReal_def, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul]
    exact hVol
  have hVol₀ : 0≤volume.real D := ENNReal.toReal_nonneg
  have hf : Measurable F := measurable_crossoverRingArcDiskShiftIntensity _ _ _ _ _
  have hG : Measurable G := hf.sub_const c
  have hBnd (p : I × ℂ) : 0≤F p ∧ F p≤K := crossoverRingArcDiskShiftIntensity_bounds _ _ _ hm hd p
  have hK₀ : 0≤K := by unfold K; positivity
  have hFG (p : I × ℂ) : ‖G p‖≤K+c := by
    change ‖F p-c‖≤K+c
    exact (norm_sub_le _ _).trans (by rw [Real.norm_of_nonneg (hBnd p).1,Real.norm_of_nonneg hc]; linarith [(hBnd p).2])
  have hG2I : Integrable (fun p ↦ (G p)^2) (μ.prod ν) := by
    refine (integrable_const ((K+c)^2)).mono' (hG.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs,← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (hFG p) 2
  have hSecond (u : ℂ) (hu : u∈D) : (∫ X,(f X u-c)^2 ∂μ)≤c^2*Q := by
    let N (X : I) := (crossoverRingArcScaledRootSum A (a n) ε m ((d*m^2)⁻¹)
      ((closedBall (u/(m:ℂ)) 1).indicator (fun _ ↦ 1)) X).toReal
    have hN : (∫ X,(N X-1)^2 ∂μ)≤Q := hn (u/(m:ℂ)) (hSup u hu)
    have hEq (X : I) : (f X u-c)^2=c^2*(N X-1)^2 := by
      change (c*N X-c)^2=c^2*(N X-1)^2
      ring
    simp_rw [hEq,integral_const_mul]
    exact mul_le_mul_of_nonneg_left hN (sq_nonneg c)
  have hIntegratedSq : (∫ p,(G p)^2 ∂μ.prod ν)≤volume.real D*(c^2*Q) := by
    rw [integral_prod_symm _ hG2I]
    have hI := hG2I.integral_prod_right
    calc
      _ ≤ ∫ _ : ℂ,c^2*Q ∂ν := by
        apply integral_mono_ae hI (integrable_const _)
        filter_upwards [ae_restrict_mem hD.measurableSet] with u hu
        exact hSecond u hu
      _ = _ := by rw [integral_const,smul_eq_mul,hVol]
  have hLp : MemLp G 2 (μ.prod ν) := MemLp.of_bound hG.aestronglyMeasurable _ (ae_of_all _ hFG)
  have hGAbsI := hLp.norm.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hOne : (∫ _ : I × ℂ,(1:ℝ) ∂μ.prod ν)=volume.real D := by
    rw [integral_const,smul_eq_mul,mul_one,hProdVol]
  have hAbs := integral_mul_norm_le_sqrt_integral_sq hLp (memLp_const (1:ℝ))
  simp only [norm_one,mul_one,one_pow,hOne] at hAbs
  have hSqrt : Real.sqrt (volume.real D*(c^2*Q))*Real.sqrt (volume.real D)=
      volume.real D*c*Real.sqrt 229*T⁻¹ := by
    rw [Real.sqrt_mul hVol₀,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc]
    unfold Q
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤229),Real.sqrt_sq (inv_nonneg.mpr hT₀.le)]
    rw [show Real.sqrt (volume.real D)*(c*(Real.sqrt 229*T⁻¹))*Real.sqrt (volume.real D)=
      (Real.sqrt (volume.real D))^2*c*Real.sqrt 229*T⁻¹ by ring,Real.sq_sqrt hVol₀]
  refine ⟨?_,?_⟩
  · change (∫ X,∫ u in D,|f X u-c| ∂volume ∂μ)≤_
    have hFub : (∫ X,∫ u in D,|f X u-c| ∂volume ∂μ)=(∫ p,‖G p‖ ∂μ.prod ν) := by
      rw [integral_prod _ hGAbsI]
      simp only [G,F,Real.norm_eq_abs,ν]
      rfl
    rw [hFub]
    exact hAbs.trans ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hIntegratedSq) (Real.sqrt_nonneg _)).trans_eq hSqrt)
  have hF2I : Integrable (fun p ↦ (F p)^2) (μ.prod ν) := by
    refine (integrable_const (K^2)).mono' (hf.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hBnd p).1 (hBnd p).2 2
  have hFSecond : (∫ p,(F p)^2 ∂μ.prod ν)≤volume.real D*c^2*(2+2*Q) := by
    have hI : Integrable (fun p ↦ 2*(G p)^2+2*c^2) (μ.prod ν) :=
      (hG2I.const_mul 2).add (integrable_const _)
    have hIeq : (∫ p,2*(G p)^2+2*c^2 ∂μ.prod ν)=2*(∫ p,(G p)^2 ∂μ.prod ν)+2*c^2*volume.real D := by
      rw [integral_add (hG2I.const_mul 2) (integrable_const (2*c^2)),integral_const_mul,integral_const,
        smul_eq_mul,hProdVol]
      ring
    refine (integral_mono hF2I hI fun p ↦ ?_).trans ?_
    · change (F p)^2≤2*(F p-c)^2+2*c^2
      nlinarith only [sq_nonneg (F p-2*c)]
    · rw [hIeq]
      nlinarith only [hIntegratedSq]
  have hDet (X : I) : (∫ u,f X u ∂ν)^2≤volume.real D*(∫ u,(f X u)^2 ∂ν) := by
    have hLpX : MemLp (fun u ↦ f X u) 2 ν := MemLp.of_bound
      (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable K
      (ae_of_all _ fun u ↦ (Real.norm_of_nonneg (hBnd (X,u)).1).trans_le (hBnd (X,u)).2)
    have hCS := integral_mul_norm_le_sqrt_integral_sq hLpX (memLp_const (1:ℝ))
    have hPos (u : ℂ) : 0≤f X u := (hBnd (X,u)).1
    simp_rw [Real.norm_of_nonneg (hPos _),norm_one,mul_one,one_pow,integral_const,smul_eq_mul,mul_one,hVol] at hCS
    have h := pow_le_pow_left₀ (integral_nonneg hPos) hCS (2:ℕ)
    rwa [mul_pow,Real.sq_sqrt (integral_nonneg (fun _ ↦ sq_nonneg _)),Real.sq_sqrt hVol₀,mul_comm] at h
  have hFD : Measurable (fun X : I ↦ ∫ u,f X u ∂ν) := hf.stronglyMeasurable.integral_prod_right'.measurable
  have hFD₀ (X : I) : 0≤∫ u,f X u ∂ν := integral_nonneg (fun u ↦ (hBnd (X,u)).1)
  have hFDI : Integrable (fun X : I ↦ (∫ u,f X u ∂ν)^2) μ := by
    have hB' (X : I) : (∫ u,f X u ∂ν)≤ν.real univ*K := by
      have hMeas : AEStronglyMeasurable (fun u ↦ f X u) ν :=
        (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      have hInt := (integrable_const K).mono' hMeas (ae_of_all _ fun u ↦
        (Real.norm_of_nonneg (hBnd (X,u)).1).trans_le (hBnd (X,u)).2)
      exact (integral_mono hInt (integrable_const K) (fun u ↦ (hBnd (X,u)).2)).trans_eq (integral_const K)
    refine (integrable_const ((ν.real univ*K)^2)).mono' (hFD.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun X ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hFD₀ X) (hB' X) _
  change (∫ X,(∫ u,f X u ∂ν)^2 ∂μ)≤_
  calc
    _ ≤ ∫ X,volume.real D*(∫ u,(f X u)^2 ∂ν) ∂μ :=
      integral_mono hFDI (hF2I.integral_prod_left.const_mul _) hDet
    _ = volume.real D*(∫ p,(F p)^2 ∂μ.prod ν) := by rw [integral_const_mul,integral_prod _ hF2I]
    _ ≤ volume.real D*(volume.real D*c^2*(2+2*Q)) := mul_le_mul_of_nonneg_left hFSecond hVol₀
    _ = _ := by unfold Q; ring

end NHBandPoisson
