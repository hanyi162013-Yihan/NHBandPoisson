module

public import NHBandPoisson.JointSpectralPointProcessLaw
public import NHBandPoisson.SeparatedWindowPointProcessLimit
public import NHBandPoisson.GrowingWindowDensityRatio

/-! Moving centers whose unfolded distances diverge have independent
full planar Poisson limits, initially using a common unfolding factor. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

open PlanarVagueMeasure FinitePlanarPoisson

theorem poissonObservationErrorScale_add_const_le (W N : ℕ) {R A : ℝ} (hR : 0≤R) (hA : 0≤A) :
    poissonObservationErrorScale W N (R+A)≤((1+A)^2*Real.sqrt (1+A))*poissonObservationErrorScale W N R := by
  unfold poissonObservationErrorScale
  have hR' : 0≤1+R := by linarith
  have hA' : 0≤1+A := by linarith
  have h : 1+(R+A)≤(1+A)*(1+R) := by nlinarith only [mul_nonneg hA hR]
  calc
    _ ≤ ((1+A)*(1+R))^2*Real.sqrt ((1+A)*(1+R))*Real.sqrt (Real.sqrt (poissonBandwidthRatio W N)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ (by positivity) h _) (Real.sqrt_le_sqrt h)
          (Real.sqrt_nonneg _) (sq_nonneg _)) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul hA']; ring

theorem tendsto_poissonObservationErrorScale_add_const
    (W N : ℕ → ℕ) (R : ℕ → ℝ) (hR : ∀ n,0≤R n)
    (h : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (N n) (R n)) atTop (𝓝 0))
    {A : ℝ} (hA : 0≤A) :
    Tendsto (fun n ↦ poissonObservationErrorScale (W n) (N n) (R n+A)) atTop (𝓝 0) := by
  have hUp : Tendsto (fun n ↦ ((1+A)^2*Real.sqrt (1+A))*poissonObservationErrorScale (W n) (N n) (R n))
      atTop (𝓝 0) := by simpa only [mul_zero] using h.const_mul ((1+A)^2*Real.sqrt (1+A))
  exact squeeze_zero (fun n ↦ poissonObservationErrorScale_nonneg _ _ (by linarith only [hA,hR n]))
    (fun n ↦ poissonObservationErrorScale_add_const_le _ _ (hR n) hA) hUp

theorem measure_ofFinite_map_locations {J : Type*} [Fintype J] (x : J → ℂ)
    {T : ℂ → ℂ} (hT : Measurable T) :
    (ofFinite x).measure.map T = (ofFinite (T ∘ x)).measure := by
  change (∑ j,Measure.dirac (x j)).map T = ∑ j,Measure.dirac (T (x j))
  rw [Measure.map_finset_sum hT.aemeasurable]
  simp only [Measure.map_dirac' hT]

theorem measure_configuration_recenteredBandWindowState {W L : ℕ} {I : Type*}
    {s : ℝ} (hs : s ≠ 0) (z : ℂ) {B : I → Set ℂ} (hB : ∀ i,MeasurableSet (B i))
    (a : I → ℂ) (A : BandMatrix W L) (i : I) :
    (configuration (recenteredBandWindowState s z B a A i)).measure =
      (jointScaledBandConfiguration (fun _ : I ↦ s) (fun i ↦ z+a i/(s:ℂ)) A i).measure.restrict (B i) := by
  let T (w : ℂ) := w-a i
  have hT : Measurable T := measurable_id.sub_const (a i)
  let x j := (s:ℂ)*(orderedEigenvalues A j-z)
  change (configuration (mapLocations T (windowState (translatedWindow (a i) (B i)) x))).measure = _
  rw [measure_configuration_mapLocations hT,
    measure_configuration_windowState_eq_restrict _ (measurableSet_translatedWindow (a i) (hB i)),
    translatedWindow_eq_preimage,← Measure.restrict_map hT (hB i),
    measure_ofFinite_map_locations x hT]
  have hLoc : T ∘ x = fun j ↦ (s:ℂ)*(orderedEigenvalues A j-(z+a i/(s:ℂ))) := by
    funext j
    have hsC : (s:ℂ)≠0 := by exact_mod_cast hs
    change (s:ℂ)*(orderedEigenvalues A j-z)-a i = _
    field_simp
    ring
  rw [hLoc]
  rfl

theorem integral_jointLaplaceTestFunction_recenteredBandWindowFamilyLaw
    {W L : ℕ} {I : Type*} [Fintype I] (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ]
    {s : ℝ} (hs : s ≠ 0) (z : ℂ) {B : I → Set ℂ} (hB : ∀ i,MeasurableSet (B i))
    (a : I → ℂ) (f : I → PlanarLaplaceTest) (hf : ∀ i,Function.support ((f i).val:ℂ → ℝ) ⊆ B i) :
    (∫ p,jointLaplaceTestFunction f p ∂recenteredBandWindowFamilyLaw μ s z hB a) =
      ∫ p,jointLaplaceTestFunction f p ∂jointScaledBandSpectralPointProcessLaw μ (fun _ : I ↦ s)
        (fun i ↦ z+a i/(s:ℂ)) := by
  let F := jointLaplaceTestFunction f
  have hF : Measurable F := F.continuous.measurable
  have hX : Measurable (fun A : BandMatrix W L ↦ fun i ↦ configuration (recenteredBandWindowState s z B a A i)) :=
    Measurable.of_eval fun i ↦ continuous_configuration.measurable.comp (measurable_recenteredBandWindowState s z hB a i)
  change (∫ p,F p ∂μ.map (fun A i ↦ configuration (recenteredBandWindowState s z B a A i))) =
    ∫ p,F p ∂μ.map (jointScaledBandConfiguration (fun _ : I ↦ s) (fun i ↦ z+a i/(s:ℂ)))
  rw [integral_map hX.aemeasurable hF.aestronglyMeasurable,
    integral_map (measurable_jointScaledBandConfiguration _ _).aemeasurable hF.aestronglyMeasurable]
  apply integral_congr_ae
  apply ae_of_all
  intro A
  change (∏ i,(laplace (configuration (recenteredBandWindowState s z B a A i)) (f i):ℝ)) =
    ∏ i,(laplace (jointScaledBandConfiguration (fun _ : I ↦ s) (fun i ↦ z+a i/(s:ℂ)) A i) (f i):ℝ)
  apply Finset.prod_congr rfl
  intro i _
  exact congrArg Subtype.val (laplace_eq_of_measure_restrict (hB i)
    (measure_configuration_recenteredBandWindowState hs z hB a A i) (f i) (hf i))

universe u

theorem tendsto_jointRecenteredSpectralPointProcessLaw_of_separation
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} [∀ W L,IsProbabilityMeasure (μ W L)]
    (hLimit : BulkSeparatedWindowPointProcessLimit.{u} μ)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (W L : ℕ → ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    {I : Type u} [Fintype I] (a : ℕ → I → ℂ) (R : ℕ → ℝ)
    (hR : ∀ n,0≤R n) (hBounds : ∀ n i,‖a n i‖≤R n)
    (hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (2*R n+1)) atTop (𝓝 0))
    (hSep : ∀ i j,i≠j → Tendsto (fun n ↦ dist (a n i) (a n j)) atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n,z n∈bulk δ) (hν : ∀ n,0<bulkMeanDensityLimit (W n) (z n)) :
    Tendsto (fun n ↦
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
      jointScaledBandSpectralPointProcessLaw (μ (W n) (L n)) (fun _ : I ↦ s) (fun i ↦ z n+a n i/(s:ℂ)))
      atTop (𝓝 (jointUnitPlanarPoissonLaw (I:=I))) := by
  classical
  let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
  have hs n : s n ≠ 0 := (Real.sqrt_pos_of_pos (mul_pos (by
    exact_mod_cast (Nat.mul_pos (Nat.succ_le_iff.mp (hW n)) ((by decide : 0<4).trans_le (hL n)))) (hν n))).ne'
  apply tendsto_of_jointLaplace jointUnitPlanarPoissonLaw_innerRegular
  intro f
  let F := jointLaplaceTestFunction f
  have hBnd i : Bornology.IsBounded (Function.support ((f i).val : ℂ → ℝ)) :=
    (f i).val.hasCompactSupport.isBounded.subset (subset_tsupport _)
  obtain ⟨K,hK,hCov⟩ := (Bornology.isBounded_iUnion.mpr hBnd).subset_ball_lt 0 (0:ℂ)
  let B (_ : I) := closedBall (0:ℂ) K
  have hB (i : I) : MeasurableSet (B i) := measurableSet_closedBall
  have hBsup (i : I) : Function.support ((f i).val : ℂ → ℝ) ⊆ B i :=
    (subset_iUnion _ i).trans (hCov.trans ball_subset_closedBall)
  have hDis : ∀ᶠ n in atTop,∀ i j,i≠j →
      volume (translatedWindow (a n i) (B i)∩translatedWindow (a n j) (B j))=0 := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases h : i=j
    · exact Eventually.of_forall fun n hn ↦ (hn h).elim
    · filter_upwards [(hSep i j h).eventually_gt_atTop (2*K)] with n hn _
      rw [(disjoint_translatedWindow_of_separation (B:=B i) (D:=B j) Subset.rfl Subset.rfl hn).inter_eq,
        measure_empty]
  let S n := R n+K+1
  have hS n : 0<S n := by linarith only [hR n,hK]
  have hAS n i : K+‖a n i‖<S n := by linarith only [hBounds n i]
  have hSGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (2*S n+1))
      atTop (𝓝 0) := by
    have he n : 2*S n+1=2*R n+1+(2*K+2) := by unfold S; ring
    simp_rw [he]
    exact tendsto_poissonObservationErrorScale_add_const W (fun n ↦ W n*L n) (fun n ↦ 2*R n+1)
      (fun n ↦ by linarith only [hR n]) hGrowth (by linarith)
  have h := hLimit δ hδ hδ' W L hW hL hN hScale I B K hK.le hB (fun i ↦ Subset.rfl)
    a S hS hAS hSGrowth hDis z hz
  have hF := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h F
  rw [integral_jointLaplaceTestFunction_independentWindowFamilyLaw hB _ f hBsup] at hF
  have hEq n := integral_jointLaplaceTestFunction_recenteredBandWindowFamilyLaw
    (μ (W n) (L n)) (hs n) (z n) hB (a n) f hBsup
  change Tendsto (fun n ↦ ∫ p,F p ∂jointScaledBandSpectralPointProcessLaw (μ (W n) (L n))
    (fun _ : I ↦ s n) (fun i ↦ z n+a n i/(s n:ℂ))) atTop (𝓝 (∫ p,F p ∂jointUnitPlanarPoissonLaw (I:=I)))
  exact hF.congr' (Eventually.of_forall hEq)

end NHBandPoisson
