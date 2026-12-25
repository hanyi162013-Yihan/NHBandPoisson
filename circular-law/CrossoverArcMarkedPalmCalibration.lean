module

public import CrossoverArcPalmLocationCalibration
public import NHBandPoisson.CrossoverArcPrincipalMarkedPathTestLimit

/-! Absolute calibration of general zero-field spatial border moments
under arbitrary bounded microscopic diagonal profiles. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "A" => AddCircle (1:ℝ)
local notation "H" => (AddCircle.haarAddCircle : Measure A)

private theorem crossoverArcSpatialBorderSquaredMoment_zeroColumn
    {l k m : ℕ} (d : (Fin 1⊕Fin m)≃Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    (σ : ℝ≥0) (a z : (Fin 1⊕Fin m)→ℂ) (u : ComplexUnitary (Fin 1⊕Fin m)) :
    crossoverArcSpatialBorderSquaredMoment d q σ a z u (fun _ ↦ 0)=0 := by
  rw [← lintegral_crossoverRankOneSpatialBorder_norm_sq]
  have h x : crossoverRankOneSpatialBorder d q a z u (fun _ ↦ 0) x=0 := by
    unfold crossoverRankOneSpatialBorder
    apply Matrix.det_eq_zero_of_column_eq_zero (Sum.inl 0)
    intro i
    simp
  simp [h]

private theorem crossoverArcCompanionPinnedSignedFactor_zero_mark
    {l : ℕ} (m : ℤ) (k : ℕ) (a : Fin (l+1)→ℂ) (v : Fin l→ℝ×ℝ) :
    crossoverArcCompanionPinnedSignedFactor m k a 0 0 0 v=0 := by
  have hDet (x : Fin (l+1)→ℝ) : (crossoverArcCenteredCompanionMatrix
      (crossoverPinnedRankOnePositive m v) (crossoverPinnedRankOneAngle m v) a 0 0
      (fun i ↦ (x i:ℂ))).det=0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero (Sum.inr (Sum.inl ()))
    rintro (i|i)
    · rcases i with i|i <;>
        simp [crossoverArcCenteredCompanionMatrix,crossoverArcCanonicalWeightedBorder,
          crossoverPairedNormalColumns]
    · simp [crossoverArcCenteredCompanionMatrix,crossoverArcCanonicalWeightedBorder]
  simp [crossoverArcCompanionPinnedSignedFactor,crossoverArcCompanionSignedFactor,
    crossoverArcCenteredCompanionRadialIntegrand,hDet]

def crossoverArcCenterDensityMarkedPathTest {l : ℕ} (k : ℕ) (g : ℝ→ℂ)
    (a : Fin (l+1)→ℂ) (ψ : P→ℝ) : ℝ≥0∞ :=
  let m := l+(l+1)*k
  let h : (l+1)*(1+k)=m+1 := by dsimp only [m]; ring
  let ε : ℂ := (crossoverArcIntervalMicroscopicScale l k : ℂ)
  crossoverArcSpatialCompanionDensityMarkedPathTest h (Nat.add_comm 1 m)
    (fun i ↦ ε*a i) (fun i ↦ g (quadraticRingSiteTime i)) ε 0 0
    (fun x ↦ ENNReal.ofReal (ψ (crossoverRankOneFreeLogPath x)))

private theorem crossoverArcCenterDensityMarkedPathTest_eq_chart_of_zero_samples
    {l : ℕ} (k : ℕ) (g : ℝ→ℂ) (a : Fin (l+1)→ℂ) (ψ : P→ℝ)
    (hg : ∀ i : Fin (l+1),g (quadraticRingSiteTime i)=0) :
    crossoverArcCenterDensityMarkedPathTest k g a ψ=
      ENNReal.ofReal (Real.pi⁻¹*
        (crossoverArcPrincipalMarkedPathTestMoment k g a (fun p ↦ (ψ p:ℂ))).re) := by
  have hZero : (fun i : Fin (l+1) ↦ g (quadraticRingSiteTime i))=0 := funext hg
  simp only [crossoverArcCenterDensityMarkedPathTest,crossoverArcPrincipalMarkedPathTestMoment,hZero]
  simp [crossoverArcSpatialCompanionDensityMarkedPathTest,crossoverArcSpatialBorderSquaredMoment_zeroColumn,
    crossoverArcCompanionChartIntegral,crossoverArcCompanionPinnedSignedFactor_zero_mark]

theorem eventually_crossoverArcCenterDensityMarkedPathTest_eq_chart_moving_marks
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (g : ℕ→ℝ→ℂ) (hg₁ : ∀ n t,‖g n t‖≤1)
    (a : ∀ n,Fin (l n+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B)
    (ψ : P→ℝ) (hψ : Measurable ψ) (hψ₀ : ∀ p,0≤ψ p) (hψ₁ : ∀ p,ψ p≤1) :
    ∀ᶠ n in atTop, crossoverArcCenterDensityMarkedPathTest (k n) (g n) (a n) ψ=
      ENNReal.ofReal (Real.pi⁻¹*
        (crossoverArcPrincipalMarkedPathTestMoment (k n) (g n) (a n) (fun p ↦ (ψ p:ℂ))).re) := by
  let σ n := crossoverArcIntervalMicroscopicScale (l n) (k n)
  let β n (i : Fin (l n+1)) := (σ n:ℂ)*a n i
  let G n (i : Fin (l n+1)) := g n (quadraticRingSiteTime i)
  obtain ⟨δ,hδ,hDefect⟩ := exists_tendsto_crossoverArcCompanionDefectSum
  let ε := min δ (Real.pi/2)
  have hε : ε∈Ioc 0 δ := ⟨lt_min hδ (half_pos Real.pi_pos),min_le_left _ _⟩
  have hπ : 2*ε≤Real.pi := by linarith only [min_le_right δ (Real.pi/2)]
  have hBudget := eventually_crossoverArcPrincipalInterval_source_bounds l k hLen hRatio 0 0 a hB ha
  have hInput : ∀ᶠ n in atTop,3≤l n+1 ∧ ((l n+1:ℕ):ℝ)≤(τ+1)*(k n+1:ℝ) ∧
      (k n+1:ℝ)*((l n+1:ℕ):ℝ)*(σ n*B+‖(0:ℂ)‖)^2≤B^2 ∧
      ‖Complex.exp (0:ℂ)‖^2≤1 ∧ (∀ i,‖β n i‖≤σ n*B) ∧ (∀ i,‖G n i‖≤1) := by
    filter_upwards [hBudget] with n hn
    exact ⟨hn.1,hn.2.1,by simpa only [mul_zero,norm_zero,add_zero] using hn.2.2.1,
      by simp,hn.2.2.2.2.1,fun _ ↦ hg₁ n _⟩
  obtain ⟨hTop,_⟩ := hDefect ε hε l k β G (fun _ ↦ 0) (fun _ ↦ 0) (fun n ↦ σ n*B)
    hk (show 0<τ+1 by positivity) (sq_nonneg B) zero_le_one hInput
  filter_upwards [hTop] with n hn
  by_cases hnG : ∃ i : Fin (l n+1),g n (quadraticRingSiteTime i)≠0
  swap
  · exact crossoverArcCenterDensityMarkedPathTest_eq_chart_of_zero_samples _ _ _ _ (not_exists_not.mp hnG)
  let m := l n+(l n+1)*k n
  let hh : (l n+1)*(1+k n)=m+1 := by unfold m; ring
  have hσ : (k n+1:ℝ)*(l n+1:ℝ)*‖(σ n:ℂ)‖^2=1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact crossoverArcIntervalMicroscopicScale_normalization _ _
  have he := crossoverArcSpatialCompanionDensityMarkedPathTest_eq_signedChart
    (hLen n) hh (Nat.add_comm 1 m) (β n) (G n) hnG (σ n:ℂ) 0 0 hσ (ε:=ε) (ρ:=2*ε)
    le_rfl hπ ψ hψ hψ₀ hψ₁
  rw [mul_zero] at he
  exact he hn

theorem eventually_crossoverArcCenterDensityMarkedPathTest_eq_chart
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (g : ℝ→ℂ) (hg₁ : ∀ t,‖g t‖≤1) (_hg₀ : ∀ᶠ n in atTop,∃ i : Fin (l n+1),g (quadraticRingSiteTime i)≠0)
    (a : ∀ n,Fin (l n+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B)
    (ψ : P→ℝ) (hψ : Measurable ψ) (hψ₀ : ∀ p,0≤ψ p) (hψ₁ : ∀ p,ψ p≤1) :
    ∀ᶠ n in atTop, crossoverArcCenterDensityMarkedPathTest (k n) g (a n) ψ=
      ENNReal.ofReal (Real.pi⁻¹*
        (crossoverArcPrincipalMarkedPathTestMoment (k n) g (a n) (fun p ↦ (ψ p:ℂ))).re) :=
  eventually_crossoverArcCenterDensityMarkedPathTest_eq_chart_moving_marks hτ l k hk hLen hRatio (fun _ ↦ g) (fun _ ↦ hg₁) a hB ha ψ hψ hψ₀ hψ₁

theorem tendsto_crossoverArcCenterDensityMarkedPathTest_of_discrepancy
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (g : ℝ→ℂ) (hg : Measurable g) (hg₁ : ∀ t,‖g t‖≤1)
    (hgc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt g t)
    (gₙ : ℕ→ℝ→ℂ) (hgₙ : ∀ n t,‖gₙ n t‖≤1)
    (hDisc : Tendsto (fun n ↦ crossoverArcMarkedMeshDiscrepancy (l n) (gₙ n) g) atTop (𝓝 0))
    (a : ∀ n,Fin (l n+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B)
    (ψ : P→ℝ) (hψ : Continuous ψ) (hψ₀ : ∀ p,0≤ψ p) (hψ₁ : ∀ p,ψ p≤1) :
    let T : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    Tendsto (fun n ↦ crossoverArcCenterDensityMarkedPathTest (k n) (gₙ n) (a n) ψ) atTop
      (𝓝 (ENNReal.ofReal (Real.pi⁻¹*(crossoverArcZeroMarkedWindingMoment T g (fun p ↦ (ψ p:ℂ))).re))) := by
  intro T
  let Ψ (p : P) := (ψ p:ℂ)
  have hM (p : P) : ‖Ψ p‖≤1 := by
    change ‖(ψ p:ℂ)‖≤1
    rw [Complex.norm_real,Real.norm_of_nonneg (hψ₀ p)]
    exact hψ₁ p
  obtain ⟨c,_,hMass,hLimitFamily⟩ := exists_tendsto_crossoverArcPrincipalMarkedPathTestMoment_of_discrepancy
    hτ l k hl hk hLen hRatio g hg hg₁ hgc gₙ hgₙ hDisc Ψ (Complex.continuous_ofReal.comp hψ) hM
  have hCenter := tendsto_crossoverRankOneSpectralDensity hτ l k hl hk hLen (by simpa using hRatio)
    (fun _ ↦ 0) 0 (by simp) tendsto_const_nhds
  have hOne : Tendsto (fun n ↦ crossoverArcCenterIntensityRatio (l n) (k n)) atTop (𝓝 1) := by
    simpa only [crossoverArcCenterIntensityRatio,mul_inv_cancel₀ Real.pi_ne_zero] using hCenter.const_mul Real.pi
  have hc : c=1 := tendsto_nhds_unique hMass hOne
  have hLimit := hLimitFamily a hB ha
  rw [hc,Complex.ofReal_one,one_mul] at hLimit
  have hRe := Complex.continuous_re.continuousAt.tendsto.comp hLimit
  have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hRe.const_mul Real.pi⁻¹)
  refine hh.congr' ?_
  filter_upwards [eventually_crossoverArcCenterDensityMarkedPathTest_eq_chart_moving_marks hτ l k hk hLen hRatio gₙ hgₙ
    a hB ha ψ hψ.measurable hψ₀ hψ₁] with n hn
  exact hn.symm

theorem tendsto_crossoverArcCenterDensityMarkedPathTest
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (g : ℝ→ℂ) (hg : Measurable g) (hg₁ : ∀ t,‖g t‖≤1)
    (hgc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt g t)
    (_hg₀ : ∀ᶠ n in atTop,∃ i : Fin (l n+1),g (quadraticRingSiteTime i)≠0)
    (a : ∀ n,Fin (l n+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B)
    (ψ : P→ℝ) (hψ : Continuous ψ) (hψ₀ : ∀ p,0≤ψ p) (hψ₁ : ∀ p,ψ p≤1) :
    let T : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    Tendsto (fun n ↦ crossoverArcCenterDensityMarkedPathTest (k n) g (a n) ψ) atTop
      (𝓝 (ENNReal.ofReal (Real.pi⁻¹*(crossoverArcZeroMarkedWindingMoment T g (fun p ↦ (ψ p:ℂ))).re))) :=
  tendsto_crossoverArcCenterDensityMarkedPathTest_of_discrepancy hτ l k hl hk hLen hRatio g hg hg₁ hgc
    (fun _ ↦ g) (fun _ ↦ hg₁) (by simp) a hB ha ψ hψ hψ₀ hψ₁

theorem tendsto_crossoverArcCenterDensityMarkedPalmLocation_of_discrepancy
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (g : ℝ→ℂ) (hg : Measurable g) (hg₁ : ∀ t,‖g t‖≤1)
    (hgc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt g t)
    (gₙ : ℕ→ℝ→ℂ) (hgₙ : ∀ n t,‖gₙ n t‖≤1)
    (hDisc : Tendsto (fun n ↦ crossoverArcMarkedMeshDiscrepancy (l n) (gₙ n) g) atTop (𝓝 0))
    (a : ∀ n,Fin (l n+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B)
    (f : P) (hf : ∀ t,0≤f t) (hf₁ : ∀ t,f t≤1) :
    let T : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    let ψ (p : P) := crossoverArcPalmLocationTest f (unitIntervalNormalizedExponentialPath 1 p)
    Tendsto (fun n ↦ crossoverArcCenterDensityMarkedPathTest (k n) (gₙ n) (a n) ψ) atTop
      (𝓝 (ENNReal.ofReal Real.pi⁻¹*
        ∫⁻ x : A,ENNReal.ofReal (f (crossoverRankOneMarkTimeIco x))*
          crossoverContinuumCofactorSecondMoment T (fun t : A ↦ g (crossoverRankOneMarkTime t)) x ∂H)) := by
  intro T ψ
  have hψ : Continuous ψ := (continuous_crossoverArcPalmLocationTest f).comp
    (continuous_unitIntervalNormalizedExponentialPath 1)
  have h := tendsto_crossoverArcCenterDensityMarkedPathTest_of_discrepancy hτ l k hl hk hLen hRatio g hg hg₁ hgc gₙ hgₙ hDisc a hB ha
    ψ hψ (fun _ ↦ crossoverArcPalmLocationTest_nonneg _ _) (fun _ ↦ crossoverArcPalmLocationTest_le_one _ _)
  have hT : 0 < T := by exact_mod_cast (show (0:ℝ)<3*τ/2 by positivity)
  change Tendsto (fun n ↦ crossoverArcCenterDensityMarkedPathTest (k n) (gₙ n) (a n) ψ) atTop
    (𝓝 (ENNReal.ofReal (Real.pi⁻¹*(crossoverArcZeroMarkedWindingMoment T g
      (fun p ↦ (crossoverArcPalmLocationTest f (unitIntervalNormalizedExponentialPath 1 p):ℂ))).re))) at h
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
    ofReal_crossoverArcZeroMarkedWindingMoment_re_eq_location T hT g hg hg₁ f hf hf₁] at h
  exact h

theorem tendsto_crossoverArcCenterDensityMarkedPalmLocation
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (g : ℝ→ℂ) (hg : Measurable g) (hg₁ : ∀ t,‖g t‖≤1)
    (hgc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt g t)
    (_hg₀ : ∀ᶠ n in atTop,∃ i : Fin (l n+1),g (quadraticRingSiteTime i)≠0)
    (a : ∀ n,Fin (l n+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B)
    (f : P) (hf : ∀ t,0≤f t) (hf₁ : ∀ t,f t≤1) :
    let T : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    let ψ (p : P) := crossoverArcPalmLocationTest f (unitIntervalNormalizedExponentialPath 1 p)
    Tendsto (fun n ↦ crossoverArcCenterDensityMarkedPathTest (k n) g (a n) ψ) atTop
      (𝓝 (ENNReal.ofReal Real.pi⁻¹*
        ∫⁻ x : A,ENNReal.ofReal (f (crossoverRankOneMarkTimeIco x))*
          crossoverContinuumCofactorSecondMoment T (fun t : A ↦ g (crossoverRankOneMarkTime t)) x ∂H)) :=
  tendsto_crossoverArcCenterDensityMarkedPalmLocation_of_discrepancy hτ l k hl hk hLen hRatio g hg hg₁ hgc
    (fun _ ↦ g) (fun _ ↦ hg₁) (by simp) a hB ha f hf hf₁

end NHBandPoisson
