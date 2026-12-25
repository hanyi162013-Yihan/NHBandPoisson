module

public import CrossoverArcPoissonIntensityMoments

/-! Conditional intensities for a finite collection of moving arcs.
The bounds use the sum of their lengths and the sum of squared lengths. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

theorem eventually_integral_crossoverArcPoissonRotatedDiskShiftIntensity_moments
    {T : ℝ} (hT : 3≤T) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 (2*T/3)))
    (d : unitInterval) (hd : 0<(d:ℝ)) (hCount : (d:ℝ)⁻¹≤2*T)
    (s : ∀ n,Fin (l n+1)) (a : ∀ n,Fin (l n+1)→ℂ)
    {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B) {D : Set ℂ} (hD : IsCompact D) :
    ∀ᶠ n in atTop,
      let f (X : BandMatrix (1+k n) (l n+1)) (u : ℂ) := crossoverRingArcDiskShiftIntensity
        (crossoverArcRotateSet (s n) (crossoverArcDiscreteInterval (l n) d)) (a n)
        (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ) (T^10) d (X,u)
      let c := (d:ℝ)/Real.pi
      (∫ X,(∫ u in D,|f X u-c|) ∂matrixLaw (1+k n) (l n+1))≤volume.real D*c*Real.sqrt 229*T⁻¹ ∧
      (∫ X,(∫ u in D,f X u)^2 ∂matrixLaw (1+k n) (l n+1))≤
        (volume.real D)^2*c^2*(2+458*(T⁻¹)^2) := by
  filter_upwards [eventually_integral_crossoverArcPoissonDiskShiftIntensity_moments
    hT l k hl hk hLen hRatio d hd hCount (fun n i ↦ a n (i+s n)) hB (fun n i ↦ ha n _) hD] with n hn
  let I := BandMatrix (1+k n) (l n+1)
  let μ := matrixLaw (1+k n) (l n+1)
  let ν := (volume : Measure ℂ).restrict D
  let A := crossoverArcDiscreteInterval (l n) d
  let ε : ℂ := crossoverArcIntervalMicroscopicScale (l n) (k n)
  let f₀ := crossoverRingArcDiskShiftIntensity (W:=1+k n) A (fun i ↦ a n (i+s n)) ε (T^10) d
  let f₁ := crossoverRingArcDiskShiftIntensity (W:=1+k n) (crossoverArcRotateSet (s n) A) (a n) ε (T^10) d
  let c := (d:ℝ)/Real.pi
  have hf₀ : Measurable f₀ := measurable_crossoverRingArcDiskShiftIntensity _ _ _ _ _
  have hF (X : I) (u : ℂ) : f₁ (X,u)=f₀ (rotateRingBlocks (s n) X,u) :=
    crossoverRingArcDiskShiftIntensity_rotateRingBlocks _ _ _ _ _ _ _ _
  have hMap := measurePreserving_rotateRingBlocks (W:=1+k n) (s n)
  have hIntegral (g : I → ℝ) (hg : Measurable g) : (∫ X,g (rotateRingBlocks (s n) X) ∂μ)=∫ X,g X ∂μ := by
    have h := integral_map (μ:=μ) hMap.measurable.aemeasurable hg.aestronglyMeasurable
    rw [hMap.map_eq] at h
    exact h.symm
  have hAbs : Measurable (fun p ↦ |f₀ p-c|) := (hf₀.sub_const c).abs
  have hG (g : I × ℂ → ℝ) (hg : Measurable g) : Measurable (fun X ↦ ∫ u,g (X,u) ∂ν) :=
    hg.stronglyMeasurable.integral_prod_right'.measurable
  change (∫ X,∫ u,|f₁ (X,u)-c| ∂ν ∂μ)≤_ ∧
    (∫ X,(∫ u,f₁ (X,u) ∂ν)^2 ∂μ)≤_
  simp only [hF]
  rw [hIntegral _ (hG _ hAbs),hIntegral _ ((hG _ hf₀).pow_const 2)]
  exact hn

/-- The two aggregate estimates of disk averaging. When the lengths sum
to one, the reference intensity in the first inequality is `1 / π`. -/
theorem eventually_integral_crossoverArcPoissonCombinedDiskShiftIntensity_moments
    {J : Type*} [Fintype J] {T : ℝ} (hT : 3≤T) (l k : ℕ→ℕ)
    (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 (2*T/3)))
    (d : J→unitInterval) (hd : ∀ j,0<(d j:ℝ)) (hCount : ∀ j,(d j:ℝ)⁻¹≤2*T)
    (s : ∀ n,J→Fin (l n+1)) (a : ∀ n,J→Fin (l n+1)→ℂ)
    {B : ℝ} (hB : 0≤B) (ha : ∀ n j i,‖a n j i‖≤B) {D : Set ℂ} (hD : IsCompact D) :
    ∀ᶠ n in atTop,
      let f (j : J) (X : BandMatrix (1+k n) (l n+1)) (u : ℂ) := crossoverRingArcDiskShiftIntensity
        (crossoverArcRotateSet (s n j) (crossoverArcDiscreteInterval (l n) (d j))) (a n j)
        (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ) (T^10) (d j) (X,u)
      let c j := (d j:ℝ)/Real.pi
      (∫ X,(∫ u in D,|(∑ j,f j X u)-(∑ j,c j)|) ∂matrixLaw (1+k n) (l n+1))≤
        volume.real D*(∑ j,c j)*Real.sqrt 229*T⁻¹ ∧
      (∑ j,∫ X,(∫ u in D,f j X u)^2 ∂matrixLaw (1+k n) (l n+1))≤
        (volume.real D)^2*(∑ j,(c j)^2)*(2+458*(T⁻¹)^2) := by
  classical
  have hAll := Filter.eventually_all.mpr (fun j : J ↦
    eventually_integral_crossoverArcPoissonRotatedDiskShiftIntensity_moments hT l k hl hk
      hLen hRatio (d j) (hd j) (hCount j) (fun n ↦ s n j) (fun n ↦ a n j) hB (fun n i ↦ ha n j i) hD)
  filter_upwards [hAll] with n hn
  intro f c
  let I := BandMatrix (1+k n) (l n+1)
  let μ := matrixLaw (1+k n) (l n+1)
  let ν := (volume : Measure ℂ).restrict D
  let A j := crossoverArcRotateSet (s n j) (crossoverArcDiscreteInterval (l n) (d j))
  let K (j : J) := (((1+k n)*(A j).card:ℕ):ℝ)/(Real.pi*(T^10)^2)
  let g (j : J) (p : I × ℂ) := f j p.1 p.2-c j
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact hD.measure_lt_top⟩
  have hT₀ : 0<T := by linarith
  have hG (j : J) : Measurable (g j) := (measurable_crossoverRingArcDiskShiftIntensity _ _ _ _ _).sub_const _
  have hBound (j : J) (p : I × ℂ) : |g j p|≤K j+c j := by
    have h := crossoverRingArcDiskShiftIntensity_bounds (W:=1+k n) (A j) (a n j)
      (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ) (m:=T^10) (by positivity) (hd j) p
    have hc : 0≤c j := div_nonneg (hd j).le Real.pi_pos.le
    change |f j p.1 p.2-c j|≤K j+c j
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg h.1,abs_of_nonneg hc]
      exact add_le_add_left h.2 _)
  have hGI (j : J) : Integrable (fun p ↦ |g j p|) (μ.prod ν) := by
    refine (integrable_const (K j+c j)).mono' (hG j).abs.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    simpa only [Real.norm_eq_abs,abs_abs] using hBound j p
  have hSum : Integrable (fun p ↦ ∑ j,|g j p|) (μ.prod ν) :=
    integrable_finsetSum _ (fun j _ ↦ hGI j)
  have hDiff : Integrable (fun p ↦ |∑ j,g j p|) (μ.prod ν) := by
    apply hSum.mono' (Finset.measurable_sum _ (fun j _ ↦ hG j)).abs.aestronglyMeasurable
    exact ae_of_all _ (fun p ↦ by simpa only [Real.norm_eq_abs,abs_abs] using Finset.abs_sum_le_sum_abs (fun j ↦ g j p) Finset.univ)
  refine ⟨?_,?_⟩
  · change (∫ X,∫ u,|(∑ j,f j X u)-(∑ j,c j)| ∂ν ∂μ)≤_
    have hEq (X : I) (u : ℂ) : (∑ j,f j X u)-(∑ j,c j)=∑ j,g j (X,u) :=
      (Finset.sum_sub_distrib _ _).symm
    simp_rw [hEq]
    rw [← integral_prod _ hDiff]
    calc
      _ ≤ ∫ p,∑ j,|g j p| ∂μ.prod ν :=
        integral_mono hDiff hSum fun p ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j,∫ X,∫ u,|g j (X,u)| ∂ν ∂μ := by
        rw [integral_finsetSum _ (fun j _ ↦ hGI j)]
        exact Finset.sum_congr rfl (fun j _ ↦ integral_prod _ (hGI j))
      _ ≤ ∑ j,volume.real D*(c j)*Real.sqrt 229*T⁻¹ := Finset.sum_le_sum fun j _ ↦ (hn j).1
      _ = _ := by simp only [← Finset.sum_mul,← Finset.mul_sum]
  · calc
      _ ≤ ∑ j,(volume.real D)^2*(c j)^2*(2+458*(T⁻¹)^2) := Finset.sum_le_sum fun j _ ↦ (hn j).2
      _ = _ := by simp only [← Finset.sum_mul,← Finset.mul_sum]

end NHBandPoisson
