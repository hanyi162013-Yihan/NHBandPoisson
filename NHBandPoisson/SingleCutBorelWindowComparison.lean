module

public import NHBandPoisson.ConfigurationWindowCountComparison
public import NHBandPoisson.RingOpenDensityBallMeans

/-! Under the single-cut scale of Proposition 5.3, the coupled ring and
path have asymptotically equal counts in any fixed bounded Borel window
after microscopic rescaling. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

theorem exists_cutPair_scaledWindowMean_upper {δ c : ℝ}
    (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c)
    (W L : ℕ→ℕ) (s : ℕ→ℝ) (hs : ∀ n,0<s n)
    (hSN : ∀ n,c*((W n*L n:ℕ):ℝ)≤(s n)^2) (hStop : Tendsto s atTop atTop)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop) (hScale : SingleCutBandwidthScale W L)
    {R : ℝ} (hR : 0≤R) :
    ∃ C≥0,∀ᶠ n in atTop,∀ z∈bulk δ,∀ U : Set ℂ,MeasurableSet U→U⊆closedBall (0:ℂ) R →
      (∫ A,(scaledBandWindowCount (s n) z U A:ℝ) ∂matrixLaw (W n) (L n))≤C*volume.real U ∧
      (∫ A,(scaledBandWindowCount (s n) z U A:ℝ) ∂openMatrixLaw (W n) (L n))≤C*volume.real U := by
  obtain ⟨C,hC,hDensity⟩ := exists_eventually_cutPair_density_upper hδ hδ' W L hW hL hN hScale
  refine ⟨C/c,div_nonneg hC hc.le,?_⟩
  filter_upwards [hDensity,hStop.eventually_ge_atTop (8*R/δ)] with n hD hsBig z hz U hU hSub
  let N : ℝ := ((W n*L n:ℕ):ℝ)
  let Q (u : ℂ) := z+u/(s n:ℂ)
  let dR (w : ℂ) := (finiteRingDensity (W n) (L n) w).toReal
  let dO (w : ℂ) := (finiteOpenDensity (W n) (L n) w).toReal
  have hw : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hℓ : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hNr : 0<N := by
    dsimp only [N]
    exact_mod_cast Nat.mul_pos hw hℓ
  have hRad : R/s n≤δ/8 := by
    apply (div_le_iff₀ (hs n)).mpr
    have hi := (div_le_iff₀ hδ).mp hsBig
    linarith
  have hGeo (u : ℂ) (hu : u∈U) : Q u∈bulk (δ/2) := by
    have hu₀ : ‖u‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hSub hu
    have he : (‖u‖+0)/s n≤δ/8 := by
      rw [add_zero]
      exact (div_le_div_of_nonneg_right hu₀ (hs n).le).trans hRad
    apply unfolded_closedBall_subset_bulk hδ hδ'.le (hs n) hz he
    rw [zero_div]
    exact mem_closedBall_self le_rfl
  have hUFin : (volume : Measure ℂ) U≠∞ :=
    ne_top_of_le_ne_top (isCompact_closedBall (0:ℂ) R).measure_lt_top.ne (measure_mono hSub)
  have hMeas {d : ℂ→ℝ} (hd : Continuous d) (hUpper : ∀ u∈U,d (Q u)≤C) :
      (N/(s n)^2)*(∫ u in U,d (Q u))≤(C/c)*volume.real U := by
    have hQI : IntegrableOn (fun u ↦ d (Q u)) U (volume : Measure ℂ) :=
      ((hd.comp (continuous_const.add (continuous_id.div_const _))).continuousOn.integrableOn_compact
        (isCompact_closedBall (0:ℂ) R)).mono_set hSub
    have hCI : IntegrableOn (fun _ : ℂ ↦ C) U (volume : Measure ℂ) := integrableOn_const hUFin
    have hInt := integral_mono_ae hQI hCI ((ae_restrict_mem hU).mono hUpper)
    rw [setIntegral_const,smul_eq_mul] at hInt
    have hFactor : N/(s n)^2≤1/c := by
      calc
        _≤N/(c*N) := div_le_div_of_nonneg_left hNr.le (mul_pos hc hNr) (hSN n)
        _=1/c := by field_simp [hc.ne',hNr.ne']
    calc
      _≤(N/(s n)^2)*(volume.real U*C) := mul_le_mul_of_nonneg_left hInt (by positivity)
      _≤(1/c)*(volume.real U*C) := mul_le_mul_of_nonneg_right hFactor
        (mul_nonneg measureReal_nonneg hC)
      _=(C/c)*volume.real U := by ring
  constructor
  · rw [integral_scaledRingWindowCount_eq_density hw hℓ (hs n) z hU]
    exact hMeas (continuous_finiteRingDensity_toReal hw hℓ) (fun u hu ↦
      ENNReal.toReal_le_of_le_ofReal hC (hD (Q u) (hGeo u hu)).1)
  · rw [integral_scaledOpenWindowCount_eq_density hw hℓ (hs n) z hU]
    exact hMeas (continuous_finiteOpenDensity_toReal hw hℓ) (fun u hu ↦
      ENNReal.toReal_le_of_le_ofReal hC (hD (Q u) (hGeo u hu)).2)

theorem tendsto_integral_abs_cutPair_scaledWindowCount_sub_zero {δ c : ℝ}
    (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c)
    (W L : ℕ→ℕ) (s : ℕ→ℝ) (z : ℕ→ℂ) (hz : ∀ n,z n∈bulk δ)
    (hs : ∀ n,0<s n) (hSN : ∀ n,c*((W n*L n:ℕ):ℝ)≤(s n)^2)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop) (hScale : SingleCutBandwidthScale W L)
    {U : Set ℂ} (hU : MeasurableSet U) (hUb : Bornology.IsBounded U) :
    Tendsto (fun n ↦ ∫ A : BandMatrix (W n) (L n),
      |(scaledBandWindowCount (s n) (z n) U A:ℝ)-
        (scaledBandWindowCount (s n) (z n) U (cutPeriodicWrap A):ℝ)| ∂matrixLaw (W n) (L n))
      atTop (𝓝 0) := by
  let N (n : ℕ) : ℝ := ((W n*L n:ℕ):ℝ)
  let μ (n : ℕ) := matrixLaw (W n) (L n)
  let X (n : ℕ) (A : BandMatrix (W n) (L n)) := fun j ↦ (s n:ℂ)*(orderedEigenvalues A j-z n)
  let Z (n : ℕ) (A : BandMatrix (W n) (L n)) := cutPeriodicWrap A
  let Y (n : ℕ) (A : BandMatrix (W n) (L n)) := X n (Z n A)
  have hMP (n : ℕ) : MeasurePreserving (Z n) (μ n) (openMatrixLaw (W n) (L n)) :=
    measurePreserving_cutPeriodicWrap (W n) (L n)
  have hX (n : ℕ) : Measurable (X n) := measurable_unfoldedRingEigenvalues (s n) (z n)
  have hY (n : ℕ) : Measurable (Y n) := (hX n).comp (hMP n).measurable
  have hNr : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hStop : Tendsto s atTop atTop := by
    have hTop := Real.tendsto_sqrt_atTop.comp (hNr.const_mul_atTop hc)
    apply tendsto_atTop_mono (fun n ↦ ?_) hTop
    simpa only [Function.comp_apply,Real.sqrt_sq (hs n).le] using Real.sqrt_le_sqrt (hSN n)
  have hCount (n : ℕ) (S : Set ℂ) (A : BandMatrix (W n) (L n)) :
      (scaledBandWindowCount (s n) (z n) S A:ℝ)=∑ j,S.indicator (1:ℂ→ℝ) (X n A j) :=
    scaledBandWindowCount_cast_eq_sum (s n) (z n) S A
  have hA (R : ℝ) (hR : 0<R) :
      ∃ C≥0,∀ᶠ n in atTop,∀ T : Set ℂ,MeasurableSet T→T⊆closedBall (0:ℂ) R →
      (∫ A,(∑ j,T.indicator (1:ℂ→ℝ) (X n A j))+
        (∑ j,T.indicator (1:ℂ→ℝ) (Y n A j)) ∂μ n)≤C*volume.real T := by
    obtain ⟨C,hC,hBound⟩ := exists_cutPair_scaledWindowMean_upper hδ hδ' hc W L s hs hSN hStop hW hL
      hN hScale hR.le
    refine ⟨2*C,by positivity,?_⟩
    filter_upwards [hBound] with n hn T hT hSub
    let F (A : BandMatrix (W n) (L n)) := ∑ j,T.indicator (1:ℂ→ℝ) (X n A j)
    have hInt (μ₀ : Measure (BandMatrix (W n) (L n))) [IsFiniteMeasure μ₀] : Integrable F μ₀ :=
      integrable_configurationWindowCount μ₀ (hX n) hT
    have hIntR : Integrable F (μ n) := hInt _
    have hIntO : Integrable F (openMatrixLaw (W n) (L n)) := hInt _
    have hIntZ : Integrable (fun A ↦ F (Z n A)) (μ n) :=
      (hMP n).integrable_comp_of_integrable hIntO
    have hEq : (∫ A,F (Z n A) ∂μ n)=∫ A,F A ∂openMatrixLaw (W n) (L n) := by
      rw [← (hMP n).map_eq,integral_map (hMP n).measurable.aemeasurable]
      exact (hMP n).map_eq ▸ hIntO.aestronglyMeasurable
    change (∫ A,F A+F (Z n A) ∂μ n)≤_
    rw [integral_add hIntR hIntZ,hEq]
    simp_rw [show F=fun A ↦ (scaledBandWindowCount (s n) (z n) T A:ℝ) from funext
      (fun A ↦ (hCount n T A).symm)]
    have h := hn (z n) (hz n) T hT hSub
    exact (add_le_add h.1 h.2).trans_eq (by ring)
  obtain ⟨C,hC,b,hb,τ,hτ,hGap⟩ := exists_singleCut_diskControl hδ hδ' (D:=1)
    zero_le_one hc W L s hs hSN hStop hW hL hN hScale
  have hDiff (R : ℝ) (hR : 0<R) (r : ℝ) (hr : 0<r) (ε : ℝ) (hε : 0<ε) :
      ∀ᶠ n in atTop,∀ u : ℂ,‖u‖≤R →
      (∫ A,|configurationDiskCount (X n A) u r-configurationDiskCount (Y n A) u r| ∂μ n)≤ε := by
    have hInv : Tendsto (fun n ↦ (N n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hNr
    have hRate := (hτ.const_mul (C*r^2)).add (hInv.const_mul b)
    simp only [mul_zero,add_zero] at hRate
    filter_upwards [hGap (max R r) (hR.trans_le (le_max_left _ _)),
      (tendsto_order.mp hRate).2 ε hε] with n hn hRte u hu
    have hCut := hn (z n) (hz n) u (hu.trans (le_max_left _ _)) r hr.le (le_max_right _ _)
    simp only [ringOpenCountGap,Real.rpow_neg_one] at hCut
    have hEq (A : BandMatrix (W n) (L n)) :
        configurationDiskCount (X n A) u r=
          (eigenvalueCountIn A (ball (z n+u/(s n:ℂ)) (r/s n)):ℝ) :=
      configurationDiskCount_unfolded_eq_eigenvalueCountIn A (hs n) (z n) u r
    simp_rw [hEq,fun A : BandMatrix (W n) (L n) ↦ show
      configurationDiskCount (Y n A) u r=
        (eigenvalueCountIn (Z n A) (ball (z n+u/(s n:ℂ)) (r/s n)):ℝ) from hEq (Z n A)]
    exact hCut.trans hRte.le
  have h := tendsto_integral_abs_configurationWindowCount_sub_zero μ X Y hX hY hA hDiff hU hUb
  simp_rw [← hCount,fun n (A : BandMatrix (W n) (L n)) ↦ show
    (∑ j,U.indicator (1:ℂ→ℝ) (Y n A j))=(scaledBandWindowCount (s n) (z n) U (Z n A):ℝ)
    from (hCount n U (Z n A)).symm] at h
  exact h

end NHBandPoisson
