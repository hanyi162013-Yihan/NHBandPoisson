module

public import NHBandPoisson.PoissonUnfoldedMeanDensityLimit
public import NHBandPoisson.PoissonWindowCountLimit
public import NHBandPoisson.UnfoldedRingMean
public import NHBandPoisson.OpenShortPathSecondMoment

/-! The unfolded first moment approaches planar area uniformly over
the bulk center and over Borel windows in a fixed bounded region. -/

@[expose] public section

open MeasureTheory Filter Metric Set
open scoped Topology BigOperators ENNReal

namespace NHBandPoisson

theorem integral_scaledBandWindowCount_eq_density {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsFiniteMeasure μ]
    {density : ℂ → ℝ≥0∞} (hdensity : Measurable density) (hfinite : ∀ w,density w≠∞)
    (hspectrum : expectedSpectrum μ =
      (volume : Measure ℂ).withDensity (fun w ↦ ((W*L:ℕ):ℝ≥0∞)*density w))
    {s : ℝ} (hs : 0<s) (z : ℂ) {B : Set ℂ} (hB : MeasurableSet B) :
    (∫ A : BandMatrix W L,(scaledBandWindowCount s z B A:ℝ) ∂μ)=
      (((W*L:ℕ):ℝ)/s^2)*(∫ u in B,(density (z+u/(s:ℂ))).toReal) := by
  let F : ℂ→ℝ := B.indicator 1
  let d (u : ℂ) := (density (z+u/(s:ℂ))).toReal
  have hF : Measurable F := measurable_const.indicator hB
  have hF₀ (u : ℂ) : 0≤F u := by by_cases hu : u∈B <;> simp [F,hu]
  have hF₁ (u : ℂ) : F u≤1 := by by_cases hu : u∈B <;> simp [F,hu]
  have hCount (A : BandMatrix W L) :
      (scaledBandWindowCount s z B A:ℝ)=∑ j,F ((s:ℂ)*(orderedEigenvalues A j-z)) :=
    scaledBandWindowCount_cast_eq_sum s z B A
  have he (u : ℂ) : F u*d u=B.indicator d u := by
    by_cases hu : u∈B <;> simp [F,hu]
  simp_rw [hCount]
  rw [integral_unfoldedTest_eq_meanDensity μ hdensity hfinite hspectrum hs z hF hF₀ hF₁]
  change (((W*L:ℕ):ℝ)/s^2)*(∫ u,F u*d u)=(((W*L:ℕ):ℝ)/s^2)*(∫ u in B,d u)
  simp_rw [he]
  rw [integral_indicator hB]

theorem integral_scaledRingWindowCount_eq_density {W L : ℕ} (hW : 0<W) (hL : 0<L)
    {s : ℝ} (hs : 0<s) (z : ℂ) {B : Set ℂ} (hB : MeasurableSet B) :
    (∫ A : BandMatrix W L,(scaledBandWindowCount s z B A:ℝ) ∂matrixLaw W L)=
      (((W*L:ℕ):ℝ)/s^2)*(∫ u in B,(finiteRingDensity W L (z+u/(s:ℂ))).toReal) :=
  integral_scaledBandWindowCount_eq_density _ ((measurable_gaussianSpectrumDensity _ _).const_mul _)
    (finiteRingDensity_ne_top hW hL) (expectedSpectrum_ring_eq_density hW hL) hs z hB

theorem integral_scaledBandWindowCount_eq_normalizedDensity {W L : ℕ} (hW : 0<W) (hL : 0<L)
    (μ : Measure (BandMatrix W L)) [IsFiniteMeasure μ]
    {density : ℂ→ℝ≥0∞} (hdensity : Measurable density) (hfinite : ∀ w,density w≠∞)
    (hspectrum : expectedSpectrum μ =
      (volume : Measure ℂ).withDensity (fun w ↦ ((W*L:ℕ):ℝ≥0∞)*density w))
    (z : ℂ) {ν : ℝ} (hν : 0<ν) {B : Set ℂ} (hB : MeasurableSet B) :
    let s := Real.sqrt (((W*L:ℕ):ℝ)*ν)
    (∫ A : BandMatrix W L,(scaledBandWindowCount s z B A:ℝ) ∂μ)=
      ∫ u in B,(density (z+u/(s:ℂ))).toReal/ν := by
  intro s
  let N : ℝ := ((W*L:ℕ):ℝ)
  have hN : 0<N := by
    dsimp only [N]
    exact_mod_cast Nat.mul_pos hW hL
  have hs : 0<s := Real.sqrt_pos_of_pos (mul_pos hN hν)
  have hs₂ : s^2=N*ν := Real.sq_sqrt (mul_nonneg hN.le hν.le)
  have hId := integral_scaledBandWindowCount_eq_density μ hdensity hfinite hspectrum hs z hB
  rw [hId]
  change (N/s^2)*(∫ u in B,(density (z+u/(s:ℂ))).toReal)=
    ∫ u in B,(density (z+u/(s:ℂ))).toReal/ν
  rw [integral_div,hs₂]
  field_simp [hN.ne',hν.ne']

theorem integral_unfoldedRingWindowCount_eq_density {W L : ℕ} (hW : 0<W) (hL : 0<L)
    (z : ℂ) (hν : 0<bulkMeanDensityLimit W z) {B : Set ℂ} (hB : MeasurableSet B) :
    let s := Real.sqrt (((W*L:ℕ):ℝ)*bulkMeanDensityLimit W z)
    (∫ A : BandMatrix W L,(scaledBandWindowCount s z B A:ℝ) ∂matrixLaw W L)=
      ∫ u in B,unfoldedRingDensity W L z u :=
  integral_scaledBandWindowCount_eq_normalizedDensity hW hL _
    ((measurable_gaussianSpectrumDensity _ _).const_mul _)
    (finiteRingDensity_ne_top hW hL) (expectedSpectrum_ring_eq_density hW hL) z hν hB

theorem abs_integral_density_sub_area_le {d : ℂ→ℝ} (hd : Continuous d)
    {R η : ℝ} {B : Set ℂ} (hB : MeasurableSet B) (hSub : B⊆closedBall (0:ℂ) R)
    (hClose : ∀ u∈B,|d u-1|≤η) :
    |(∫ u in B,d u)-volume.real B|≤η*volume.real B := by
  have hFin : (volume : Measure ℂ) B≠∞ :=
    ne_top_of_le_ne_top (isCompact_closedBall (0:ℂ) R).measure_lt_top.ne (measure_mono hSub)
  have hI : IntegrableOn d B (volume : Measure ℂ) :=
    (hd.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) R)).mono_set hSub
  have hOne : IntegrableOn (fun _ : ℂ ↦ (1:ℝ)) B (volume : Measure ℂ) := integrableOn_const hFin
  have hη : IntegrableOn (fun _ : ℂ ↦ η) B (volume : Measure ℂ) := integrableOn_const hFin
  have hArea : (∫ u in B,(1:ℝ))=volume.real B := by simp only [setIntegral_const,smul_eq_mul,mul_one]
  conv_lhs => rw [← hArea,← integral_sub hI hOne,← Real.norm_eq_abs]
  calc
    _≤∫ u in B,η := by
      apply norm_integral_le_of_norm_le hη
      filter_upwards [ae_restrict_mem hB] with u hu
      exact (Real.norm_eq_abs _).symm ▸ hClose u hu
    _=η*volume.real B := by rw [setIntegral_const,smul_eq_mul,mul_comm]

theorem abs_integral_density_sub_area_lt {d : ℂ→ℝ} (hd : Continuous d)
    {R ε : ℝ} (hε : 0<ε) {U : Set ℂ} (hU : MeasurableSet U) (hSub : U⊆closedBall (0:ℂ) R)
    (hClose : ∀ u∈closedBall (0:ℂ) R, |d u-1|≤ε/(volume.real (closedBall (0:ℂ) R)+1)) :
    |(∫ u in U,d u)-volume.real U|<ε := by
  let V := (volume : Measure ℂ).real (closedBall (0:ℂ) R)
  have hV : 0≤V := measureReal_nonneg
  let η := ε/(V+1)
  have hη : 0<η := by unfold η; positivity
  have hVol : volume.real U≤V := measureReal_mono hSub (isCompact_closedBall (0:ℂ) R).measure_lt_top.ne
  have he := abs_integral_density_sub_area_le hd hU hSub (fun u hu ↦ hClose u (hSub hu))
  calc
    _≤η*volume.real U := he
    _≤η*V := mul_le_mul_of_nonneg_left hVol hη.le
    _<ε := by
      unfold η
      rw [mul_comm,← mul_div_assoc,div_lt_iff₀ (by positivity : 0<V+1)]
      nlinarith

theorem singleCut_unfoldedRingWindowMean_uniform
    {δ c C B : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c) (hC : 0≤C) (hB : 0≤B)
    (hLower : ∀ W : ℕ,0<W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    (hUpper : ∀ W L : ℕ,0<W → 6≤L →
      B*(W:ℝ)*Real.log (2*(W:ℝ))≤(L:ℝ) →
      ∀ z∈bulk (δ/2),(finiteRingDensity W L z).toReal≤C)
    (W L : ℕ→ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : SingleCutBandwidthScale W L)
    {R ε : ℝ} (hR : 0≤R) (hε : 0<ε) :
    ∀ᶠ n in atTop,∀ z∈bulk δ,∀ U : Set ℂ,MeasurableSet U→U⊆closedBall (0:ℂ) R →
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z)
      |(∫ A : BandMatrix (W n) (L n),(scaledBandWindowCount s z U A:ℝ)
          ∂matrixLaw (W n) (L n))-volume.real U|<ε := by
  let V := (volume : Measure ℂ).real (closedBall 0 R)
  have hV : 0≤V := measureReal_nonneg
  let η := ε/(V+1)
  have hη : 0<η := by unfold η; positivity
  have hD := singleCut_unfoldedRingDensity_tendstoUniformlyOn hδ hδ' hc hC hB hLower hUpper
    W L hW hL hN hScale hR
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hD η hη] with n hn z hz U hU hSub
  have hw : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hℓ : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hν : 0<bulkMeanDensityLimit (W n) z := hc.trans_le (hLower _ hw z hz)
  let d := unfoldedRingDensity (W n) (L n) z
  have hd : Continuous d := by
    unfold d unfoldedRingDensity
    exact ((continuous_finiteRingDensity_toReal hw hℓ).comp
      (continuous_const.add (continuous_id.div_const _))).div_const _
  dsimp only
  rw [integral_unfoldedRingWindowCount_eq_density hw hℓ z hν hU]
  apply abs_integral_density_sub_area_lt hd hε hU hSub
  intro u hu
  have he := hn (z,u) (show (z,u)∈bulk δ×ˢclosedBall (0:ℂ) R from ⟨hz,hu⟩)
  simpa only [d,Real.norm_eq_abs,dist_comm,Real.dist_eq] using he.le

theorem poisson_unfoldedRingWindowMean_uniform
    {δ c C B : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c) (hC : 0≤C) (hB : 0≤B)
    (hLower : ∀ W : ℕ,0<W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    (hUpper : ∀ W L : ℕ,0<W → 6≤L →
      B*(W:ℝ)*Real.log (2*(W:ℝ))≤(L:ℝ) →
      ∀ z∈bulk (δ/2),(finiteRingDensity W L z).toReal≤C)
    (W L : ℕ→ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ (W n:ℝ)*Real.log (((W n*L n:ℕ):ℝ))^(3/2:ℝ)/
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    {R ε : ℝ} (hR : 0≤R) (hε : 0<ε) :
    ∀ᶠ n in atTop,∀ z∈bulk δ,∀ U : Set ℂ,MeasurableSet U→U⊆closedBall (0:ℂ) R →
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z)
      |(∫ A : BandMatrix (W n) (L n),(scaledBandWindowCount s z U A:ℝ)
          ∂matrixLaw (W n) (L n))-volume.real U|<ε :=
  singleCut_unfoldedRingWindowMean_uniform hδ hδ' hc hC hB hLower hUpper W L hW hL hN
    (singleCutBandwidthScale_of_poisson hN hScale) hR hε

/-- At the bandwidth of Theorem 1.4, the unfolded mean spectral measure
converges to planar area uniformly on Borel subsets of bounded regions. -/
def UnfoldedWindowMeanLimit (M : ∀ W L : ℕ,Measure (BandMatrix W L)) (ν : ℕ→ℂ→ℝ) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ (W L : ℕ→ℕ),
    (∀ n,1≤W n) → (∀ n,4≤L n) →
    Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ (W n:ℝ)*Real.log (((W n*L n:ℕ):ℝ))^(3/2:ℝ)/
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0) →
    ∀ R ε : ℝ,0≤R → 0<ε →
      ∀ᶠ n in atTop,∀ z∈bulk δ,∀ U : Set ℂ,MeasurableSet U→U⊆closedBall (0:ℂ) R →
        let s := Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) z)
        |(∫ A : BandMatrix (W n) (L n),(scaledBandWindowCount s z U A:ℝ)
            ∂M (W n) (L n))-volume.real U|<ε

/-- The first moment already converges under the single-cut bandwidth
condition of Proposition 5.3. -/
def UnfoldedSingleCutWindowMeanLimit (M : ∀ W L : ℕ,Measure (BandMatrix W L)) (ν : ℕ→ℂ→ℝ) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ (W L : ℕ→ℕ),
    (∀ n,1≤W n) → (∀ n,4≤L n) →
    Tendsto (fun n ↦ W n*L n) atTop atTop →
    SingleCutBandwidthScale W L →
    ∀ R ε : ℝ,0≤R → 0<ε →
      ∀ᶠ n in atTop,∀ z∈bulk δ,∀ U : Set ℂ,MeasurableSet U→U⊆closedBall (0:ℂ) R →
        let s := Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) z)
        |(∫ A : BandMatrix (W n) (L n),(scaledBandWindowCount s z U A:ℝ)
            ∂M (W n) (L n))-volume.real U|<ε

theorem UnfoldedSingleCutWindowMeanLimit.of_poissonBandwidth
    {M : ∀ W L : ℕ,Measure (BandMatrix W L)} {ν : ℕ→ℂ→ℝ}
    (h : UnfoldedSingleCutWindowMeanLimit M ν) : UnfoldedWindowMeanLimit M ν := by
  intro δ hδ hδ' W L hW hL hN hScale
  exact h δ hδ hδ' W L hW hL hN (singleCutBandwidthScale_of_poisson hN hScale)

abbrev UnfoldedRingWindowMeanLimit (ν : ℕ→ℂ→ℝ) : Prop :=
  UnfoldedWindowMeanLimit matrixLaw ν

theorem unfoldedRingSingleCutWindowMeanLimit_of_bulkLower
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    UnfoldedSingleCutWindowMeanLimit matrixLaw bulkMeanDensityLimit := by
  intro δ hδ hδ' W L hW hL hN hScale R ε hR hε
  obtain ⟨c,hc,hcν⟩ := hLower δ hδ hδ'
  obtain ⟨C,hC,B,hB,D,hD,M,hUpper,hOpen,hHits⟩ := exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  exact singleCut_unfoldedRingWindowMean_uniform hδ hδ' hc hC hB
    (fun w hw ↦ hcν w (Nat.succ_le_iff.mpr hw)) hUpper W L hW hL hN hScale hR hε

theorem unfoldedRingWindowMeanLimit_of_bulkLower
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    UnfoldedRingWindowMeanLimit bulkMeanDensityLimit :=
  (unfoldedRingSingleCutWindowMeanLimit_of_bulkLower hLower).of_poissonBandwidth

end NHBandPoisson
