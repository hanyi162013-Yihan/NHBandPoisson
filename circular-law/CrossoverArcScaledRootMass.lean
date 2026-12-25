module

public import CrossoverArcLogarithmicPairLimit
public import NHBandPoisson.CrossoverArcScaledRootReadout

/-! The scaled arc root measure has limiting intensity equal to area
measure divided by pi, tested against bounded-support weights. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem tendsto_lintegral_crossoverArcScaledWeightedRootSum
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (d : unitInterval) (hd : 0<(d:ℝ)) (a : ∀ n,Fin (l n+1)→ℂ)
    {B R m : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B) (_hR : 0≤R) (hm : 0 < m)
    (g : ℂ→ℝ≥0∞) (hg : Measurable g) (hg₀ : ∀ z,g z≠⊤) (hRad : ∀ z,‖z‖ > R → g z=0)
    (hV : (∫⁻ z,g z)≠⊤) :
    Tendsto (fun n ↦
      let A := crossoverArcDiscreteInterval (l n) d
      let ε : ℂ := crossoverArcIntervalMicroscopicScale (l n) (k n)
      ENNReal.ofReal (((d:ℝ)*m^2)⁻¹)*∫⁻ X : BandMatrix (1+k n) (l n+1),
        ∑' z : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A X (a n) ε),
          g ((z:ℂ)/(m:ℂ)) ∂matrixLaw (1+k n) (l n+1)) atTop
      (𝓝 (ENNReal.ofReal Real.pi⁻¹*(∫⁻ z,g z))) := by
  let ψ (z : ℂ) := g (z/(m:ℂ))
  let μ := (volume : Measure ℂ).withDensity ψ
  let C := ENNReal.ofReal (((d:ℝ)*m^2)⁻¹)
  have hmC : (m:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hψ : Measurable ψ := hg.comp (measurable_id.div_const _)
  have hψ₀ (z : ℂ) : ψ z≠⊤ := hg₀ (z/(m:ℂ))
  have hμ : μ univ=ENNReal.ofReal (m^2)*(∫⁻ z,g z) := by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      lintegral_complex_mul_left_scaling (m:ℂ) hmC ψ,Complex.norm_real,Real.norm_of_nonneg hm.le]
    congr 1
    apply lintegral_congr
    intro z
    simp only [ψ,mul_comm (m:ℂ) z,mul_div_cancel_right₀ _ hmC]
  have hμV : μ univ≠⊤ := by rw [hμ]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV
  have hμS : ∀ᵐ z ∂μ,z∈closedBall (0:ℂ) (R*m) := by
    rw [ae_iff]
    change μ (closedBall (0:ℂ) (R*m))ᶜ=0
    rw [withDensity_apply _ measurableSet_closedBall.compl]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with z hz
    have hz' : R*m<‖z‖ := lt_of_not_ge (by
      simpa only [Set.mem_compl_iff,mem_closedBall,dist_zero_right] using hz)
    apply hRad
    change R<‖z/(m:ℂ)‖
    rwa [norm_div,Complex.norm_real,Real.norm_of_nonneg hm.le,lt_div_iff₀ hm]
  have h := tendsto_lintegral_crossoverArcIntervalPinDensity_zero_weighted hτ l k hl hk hLen hRatio
    d a hB ha (isCompact_closedBall (0:ℂ) (R*m)).isBounded μ hμS hμV
  have hLim : C*(ENNReal.ofReal ((d:ℝ)/Real.pi)*μ univ)=ENNReal.ofReal Real.pi⁻¹*(∫⁻ z,g z) := by
    rw [hμ,← mul_assoc,← mul_assoc]
    unfold C
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hd.ne',hm.ne',Real.pi_pos.ne']
  have hT := ENNReal.Tendsto.const_mul (a:=C) h (Or.inr ENNReal.ofReal_ne_top)
  rw [hLim] at hT
  refine hT.congr fun n ↦ ?_
  dsimp only
  congr 1
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ hψ (ae_of_all _ fun z ↦ (hψ₀ z).lt_top)]
  change (∫⁻ z,ψ z*crossoverArcIntervalPinDensity (k n) z 0 d (a n))=_
  rw [← crossoverArcIntervalWeightedRootMeasure_mass _ _ _ ψ hψ hψ₀,← lintegral_one,
    lintegral_crossoverRingArcWeightedRootMeasure _ _ _ _ hψ _ measurable_const]
  simp only [ψ,mul_one]

theorem tendsto_integral_crossoverRingArcScaledRootSum_toReal
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (d : unitInterval) (hd : 0<(d:ℝ)) (a : ∀ n,Fin (l n+1)→ℂ)
    {B R m : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B) (hR : 0≤R) (hm : 0 < m)
    (g : ℂ→ℝ≥0∞) (hg : Measurable g) (hg₀ : ∀ z,g z≠⊤) (hRad : ∀ z,‖z‖ > R → g z=0)
    (hV : (∫⁻ z,g z)≠⊤) :
    Tendsto (fun n ↦ ∫ X : BandMatrix (1+k n) (l n+1),
      (crossoverRingArcScaledRootSum (crossoverArcDiscreteInterval (l n) d) (a n)
        (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ) m (((d:ℝ)*m^2)⁻¹) g X).toReal
      ∂matrixLaw (1+k n) (l n+1)) atTop
      (𝓝 (Real.pi⁻¹*(∫ z,(g z).toReal))) := by
  let h := ((d:ℝ)*m^2)⁻¹
  let F (n : ℕ) := crossoverRingArcScaledRootSum (W:=1+k n) (crossoverArcDiscreteInterval (l n) d)
    (a n) (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ) m h g
  have hFinite (n : ℕ) (X : BandMatrix (1+k n) (l n+1)) : F n X≠⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (crossoverRingArcRootSum_ne_top _ _ _ _ _ (fun z ↦ hg₀ _))
  have hM (n : ℕ) : Measurable (F n) := measurable_crossoverRingArcScaledRootSum _ _ _ _ _ _ hg
  have hBase := tendsto_lintegral_crossoverArcScaledWeightedRootSum hτ l k hl hk hLen hRatio
    d hd a hB ha hR hm g hg hg₀ hRad hV
  have hEq (n : ℕ) : (∫⁻ X,F n X ∂matrixLaw (1+k n) (l n+1))=
      ENNReal.ofReal h*∫⁻ X,crossoverRingArcRootSum (crossoverArcDiscreteInterval (l n) d) (a n)
        (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ) (fun p ↦ g (p.2/(m:ℂ))) X
          ∂matrixLaw (1+k n) (l n+1) :=
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hT : Tendsto (fun n ↦ ∫⁻ X,F n X ∂matrixLaw (1+k n) (l n+1)) atTop
      (𝓝 (ENNReal.ofReal Real.pi⁻¹*(∫⁻ z,g z))) :=
    hBase.congr (fun n ↦ (hEq n).symm)
  have hLim : (ENNReal.ofReal Real.pi⁻¹*(∫⁻ z,g z)).toReal=Real.pi⁻¹*(∫ z,(g z).toReal) := by
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le),
      integral_toReal hg.aemeasurable (ae_of_all _ fun z ↦ (hg₀ z).lt_top)]
  have hR := (ENNReal.continuousAt_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV)).tendsto.comp hT
  rw [hLim] at hR
  exact hR.congr fun n ↦ (integral_toReal (hM n).aemeasurable (ae_of_all _ fun X ↦ (hFinite n X).lt_top)).symm

theorem tendsto_integral_crossoverRingArcScaledRootSum_ofReal
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (d : unitInterval) (hd : 0<(d:ℝ)) (a : ∀ n,Fin (l n+1)→ℂ)
    {B R m C : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B) (hR : 0≤R) (hm : 0 < m)
    (g : ℂ→ℝ) (hg : Measurable g) (hg₀ : ∀ z,0≤g z) (hgB : ∀ z,g z≤C) (hRad : ∀ z,‖z‖ > R → g z=0) :
    Tendsto (fun n ↦ ∫ X : BandMatrix (1+k n) (l n+1),
      (crossoverRingArcScaledRootSum (crossoverArcDiscreteInterval (l n) d) (a n)
        (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ) m (((d:ℝ)*m^2)⁻¹)
        (fun z ↦ ENNReal.ofReal (g z)) X).toReal ∂matrixLaw (1+k n) (l n+1)) atTop
      (𝓝 (Real.pi⁻¹*(∫ z,g z))) := by
  let D := closedBall (0:ℂ) R
  have hV : (∫⁻ z,ENNReal.ofReal (g z))≠⊤ := by
    have hBound : (∫⁻ z,ENNReal.ofReal (g z))≤∫⁻ z,D.indicator (fun _ ↦ ENNReal.ofReal C) z := by
      apply lintegral_mono
      intro z
      by_cases hz : z∈D
      · simpa only [indicator_of_mem hz] using ENNReal.ofReal_le_ofReal (hgB z)
      · have hz' : R<‖z‖ := lt_of_not_ge fun h ↦ hz (by simpa only [D,mem_closedBall,dist_zero_right])
        simp only [hRad z hz',ENNReal.ofReal_zero,indicator_of_notMem hz,le_refl]
    rw [lintegral_indicator_const measurableSet_closedBall] at hBound
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (isCompact_closedBall _ _).measure_lt_top.ne) hBound
  have h := tendsto_integral_crossoverRingArcScaledRootSum_toReal hτ l k hl hk hLen hRatio
    d hd a hB ha hR hm (fun z ↦ ENNReal.ofReal (g z)) hg.ennreal_ofReal (fun _ ↦ ENNReal.ofReal_ne_top)
    (fun z hz ↦ by rw [hRad z hz,ENNReal.ofReal_zero]) hV
  simpa only [ENNReal.toReal_ofReal (hg₀ _)] using h

theorem eventually_integral_crossoverRingArcScaledLogarithmicPairSum_toReal_le
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (d : unitInterval) (hd : 0<(d:ℝ)) (a : ∀ n,Fin (l n+1)→ℂ)
    {B R s m : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B) (hR : 0≤R) (hs : 0 < s) (hm : 0 < m)
    (g : ℂ→ℝ≥0∞) (hg : Measurable g) (hg₀ : ∀ z,g z≠⊤) (hRad : ∀ z,‖z‖ > R → g z=0)
    (hV : (∫⁻ z,g z)≠⊤) (hV₀ : 0<(∫⁻ z,g z).toReal) :
    ∀ η>0,∀ᶠ n in atTop,
      let F (X : BandMatrix (1+k n) (l n+1)) := (crossoverRingArcScaledLogarithmicPairSum
        (crossoverArcDiscreteInterval (l n) d) (a n) (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ)
        s m (((d:ℝ)*m^2)⁻¹) g X).toReal
      Integrable F (matrixLaw (1+k n) (l n+1)) ∧
      (∫ X,F X ∂matrixLaw (1+k n) (l n+1))≤
        (1+Real.sqrt (3*τ/2)/(s*m))*(∫⁻ z,g z).toReal/Real.pi^2+η := by
  intro η hη
  let h := ((d:ℝ)*m^2)⁻¹
  filter_upwards [eventually_crossoverArcDiskScaledLogarithmicPairMoment_le hτ l k hl hk hLen hRatio
    d hd a hB ha hR hs hm g hg hg₀ hRad hV hV₀ η hη] with n hn
  let A := crossoverArcDiscreteInterval (l n) d
  let ε : ℂ := crossoverArcIntervalMicroscopicScale (l n) (k n)
  let F := crossoverRingArcScaledLogarithmicPairSum (W:=1+k n) A (a n) ε s m h g
  let μ := matrixLaw (1+k n) (l n+1)
  let C := (1+Real.sqrt (3*τ/2)/(s*m))*(∫⁻ z,g z).toReal/Real.pi^2+η
  have hC : 0≤C := by unfold C; positivity
  have hF : Measurable F := measurable_crossoverRingArcScaledLogarithmicPairSum A (a n) ε s m h g hg
  have hTop (X : BandMatrix (1+k n) (l n+1)) : F X≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (crossoverRingArcRootSum_ne_top _ _ _ _ _ (fun z ↦ ENNReal.mul_ne_top (hg₀ _)
      (crossoverRingArcLogarithmicCompanion_ne_top _ _ _ _ _)))
  have hEq : (∫⁻ X,F X ∂μ)=crossoverArcDiskScaledLogarithmicPairMoment (k n) d (a n) s m g := by
    unfold F crossoverRingArcScaledLogarithmicPairSum crossoverArcDiskScaledLogarithmicPairMoment
    dsimp only
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 2
    unfold h
    field_simp [hd.ne',hm.ne',hs.ne',Real.pi_pos.ne']
  have hLe : (∫⁻ X,F X ∂μ)≤ENNReal.ofReal C := hEq.le.trans hn
  have hI : Integrable (fun X ↦ (F X).toReal) μ := by
    apply (lintegral_ofReal_ne_top_iff_integrable hF.ennreal_toReal.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)).mp
    simp only [ENNReal.ofReal_toReal (hTop _)]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLe
  refine ⟨hI,?_⟩
  change (∫ X,(F X).toReal ∂μ)≤C
  rw [integral_toReal hF.aemeasurable (ae_of_all _ fun X ↦ (hTop X).lt_top)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLe).trans_eq (ENNReal.toReal_ofReal hC)

end NHBandPoisson
