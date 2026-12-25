module

public import NHBandPoisson.CoupledDiskLaplace
public import NHBandPoisson.PlanarBorelWindowApproximation
public import Mathlib.Topology.MetricSpace.ThickenedIndicator
public import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! Expected disk count errors transfer to bounded Borel windows if
the two marginal mean measures are bounded above by planar area. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology BigOperators CompactlySupported

namespace NHBandPoisson

theorem exists_continuous_windowIndicator_approximation {S : Set ℂ} (hS : MeasurableSet S)
    {R ε : ℝ} (hSub : S⊆ball (0:ℂ) R) (hε : 0<ε) :
    ∃ (f : C_c(ℂ,ℝ)) (T : Set ℂ),MeasurableSet T ∧ T⊆ball 0 R ∧ volume.real T<ε ∧
      (∀ w,0≤f w) ∧ (∀ w,f w≤1) ∧
      ∀ w,|S.indicator (1:ℂ→ℝ) w-f w|≤T.indicator (1:ℂ→ℝ) w := by
  let η := ENNReal.ofReal ε
  have hη : η≠0 := ENNReal.ofReal_ne_zero_iff.mpr hε
  have hHalf : η/2≠0 := ENNReal.div_ne_zero.mpr ⟨hη,by norm_num⟩
  have hFin : (volume : Measure ℂ) S≠∞ := ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hSub)
  obtain ⟨K,hKS,hK,hSK⟩ := hS.exists_isCompact_sdiff_lt hFin hHalf
  obtain ⟨V,hKV,hV,hVol⟩ := hK.exists_isOpen_lt_add (μ:=(volume : Measure ℂ)) hHalf
  let U := V∩ball (0:ℂ) R
  have hU : IsOpen U := hV.inter isOpen_ball
  have hKU : K⊆U := subset_inter hKV (hKS.trans hSub)
  obtain ⟨ρ,hρ,hThick⟩ := hK.exists_cthickening_subset_open hU hKU
  let g := thickenedIndicator hρ K
  let f₀ : C(ℂ,ℝ) := ⟨fun w ↦ (g w:ℝ),NNReal.continuous_coe.comp g.continuous⟩
  have hOut (w : ℂ) (hw : w∉cthickening ρ K) : f₀ w=0 := by
    have hz : w∉thickening ρ K := fun hw' ↦ hw (thickening_subset_cthickening ρ K hw')
    change (g w:ℝ)=0
    rw [show g w=0 from thickenedIndicator_zero hρ K hz,NNReal.coe_zero]
  let f : C_c(ℂ,ℝ) := ⟨f₀,hK.cthickening.of_isClosed_subset isClosed_closure
    (closure_minimal (fun w hw ↦ by by_contra hn; exact hw (hOut w hn)) isClosed_cthickening)⟩
  have hf₀ (w : ℂ) : 0≤f w := NNReal.zero_le_coe
  have hf₁ (w : ℂ) : f w≤1 := by
    change (g w:ℝ)≤1
    exact_mod_cast thickenedIndicator_le_one hρ K w
  let T := (S∪U)\K
  have hT : MeasurableSet T := (hS.union hU.measurableSet).diff hK.measurableSet
  have hTSub : T⊆ball (0:ℂ) R := sdiff_subset.trans (union_subset hSub inter_subset_right)
  have hTK : T⊆(S\K)∪(V\K) := by
    intro w hw
    exact hw.1.elim (fun h ↦ Or.inl ⟨h,hw.2⟩) (fun h ↦ Or.inr ⟨h.1,hw.2⟩)
  have hVK : volume (V\K)<η/2 :=
    measure_sdiff_lt_of_lt_add hK.measurableSet.nullMeasurableSet hKV hK.measure_lt_top.ne hVol
  have hArea : volume T<η := calc
    _≤volume (S\K)+volume (V\K) := (measure_mono hTK).trans (measure_union_le _ _)
    _<η/2+η/2 := ENNReal.add_lt_add hSK hVK
    _=η := ENNReal.add_halves _
  have hSmall : volume.real T<ε := by
    have he := (ENNReal.toReal_lt_toReal (ne_top_of_lt hArea) ENNReal.ofReal_ne_top).mpr hArea
    simpa only [η,measureReal_def,ENNReal.toReal_ofReal hε.le] using he
  refine ⟨f,T,hT,hTSub,hSmall,hf₀,hf₁,?_⟩
  intro w
  by_cases hw : w∈T
  · rw [Set.indicator_of_mem hw,Pi.one_apply]
    by_cases hws : w∈S
    · rw [Set.indicator_of_mem hws,Pi.one_apply,abs_le]
      exact ⟨by linarith [hf₁ w],by linarith [hf₀ w]⟩
    · rw [Set.indicator_of_notMem hws,zero_sub,abs_neg,abs_of_nonneg (hf₀ w)]
      exact hf₁ w
  · rw [Set.indicator_of_notMem hw]
    by_cases hwK : w∈K
    · rw [Set.indicator_of_mem (hKS hwK),Pi.one_apply]
      have he : f w=1 := by
        change (g w:ℝ)=1
        rw [show g w=1 from thickenedIndicator_one hρ K hwK,NNReal.coe_one]
      rw [he,sub_self,abs_zero]
    · have hOutS : w∉S := fun h ↦ hw ⟨Or.inl h,hwK⟩
      have hOutU : w∉U := fun h ↦ hw ⟨Or.inr h,hwK⟩
      have he : f w=0 := hOut w (fun h ↦ hOutU (hThick h))
      rw [Set.indicator_of_notMem hOutS,he,sub_self,abs_zero]

theorem integrable_configurationWindowCount {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω→I→ℂ} (hX : Measurable X)
    {B : Set ℂ} (hB : MeasurableSet B) :
    Integrable (fun p ↦ ∑ i,B.indicator (1:ℂ→ℝ) (X p i)) μ := by
  let f : ℂ→ℝ := B.indicator 1
  have hMeas : Measurable f := measurable_const.indicator hB
  have hBounds (w : ℂ) : 0≤f w ∧ f w≤1 := by by_cases hw : w∈B <;> simp [f,hw]
  exact integrable_configurationTest_sum μ hX hMeas (fun w ↦ (hBounds w).1) (fun w ↦ (hBounds w).2)

private theorem abs_sum_windowIndicator_sub_le {I : Type*} [Fintype I] (x : I→ℂ)
    {S T : Set ℂ} {f : ℂ→ℝ} (hFit : ∀ w,|S.indicator (1:ℂ→ℝ) w-f w|≤T.indicator (1:ℂ→ℝ) w) :
    |(∑ i,S.indicator (1:ℂ→ℝ) (x i))-(∑ i,f (x i))|≤∑ i,T.indicator (1:ℂ→ℝ) (x i) := by
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hFit (x i))

set_option maxHeartbeats 600000 in
theorem tendsto_integral_abs_configurationWindowCount_sub_zero
    {Ω I J : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    [∀ n,Fintype (I n)] [∀ n,Fintype (J n)]
    (μ : (n : ℕ)→Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)]
    (X : (n : ℕ)→Ω n→I n→ℂ) (Y : (n : ℕ)→Ω n→J n→ℂ)
    (hX : ∀ n,Measurable (X n)) (hY : ∀ n,Measurable (Y n))
    (hArea : ∀ R>0,∃ C≥0,∀ᶠ n in atTop,∀ T : Set ℂ,
      MeasurableSet T → T⊆closedBall (0:ℂ) R →
      (∫ p,(∑ i,T.indicator (1:ℂ→ℝ) (X n p i))+
        (∑ j,T.indicator (1:ℂ→ℝ) (Y n p j)) ∂μ n)≤C*volume.real T)
    (hDiff : ∀ R>0,∀ r>0,∀ ε>0,∀ᶠ n in atTop,∀ u : ℂ,‖u‖≤R →
      (∫ p,|configurationDiskCount (X n p) u r-configurationDiskCount (Y n p) u r| ∂μ n)≤ε)
    {S : Set ℂ} (hS : MeasurableSet S) (hSb : Bornology.IsBounded S) :
    Tendsto (fun n ↦ ∫ p,|(∑ i,S.indicator (1:ℂ→ℝ) (X n p i))-
      (∑ j,S.indicator (1:ℂ→ℝ) (Y n p j))| ∂μ n) atTop (𝓝 0) := by
  have hMass (R : ℝ) (hR : 0<R) : ∃ C≥0,∀ᶠ n in atTop,
      (∫ p,configurationDiskCount (X n p) 0 R+configurationDiskCount (Y n p) 0 R ∂μ n)≤C := by
    obtain ⟨C,hC,hBound⟩ := hArea R hR
    refine ⟨C*volume.real (ball (0:ℂ) R),mul_nonneg hC measureReal_nonneg,?_⟩
    filter_upwards [hBound] with n hn
    exact hn (ball 0 R) measurableSet_ball ball_subset_closedBall
  obtain ⟨R,hR,hSub⟩ := hSb.subset_ball_lt 0 (0:ℂ)
  obtain ⟨C,hC,hBound⟩ := hArea R hR
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε/(4*(C+1))
  have hη : 0<η := by unfold η; positivity
  obtain ⟨f,T,hT,hTSub,hSmall,hf₀,hf₁,hFit⟩ := exists_continuous_windowIndicator_approximation hS hSub hη
  have hCpt := f.hasCompactSupport
  have hF := tendsto_integral_abs_configurationFunction_sub_zero μ X Y hX hY hMass hDiff
    f.continuous hCpt hf₀ id (fun _ _ _ _ ↦ le_rfl)
    (fun n ↦ integrable_configurationTest_sum (μ n) (hX n) f.continuous.measurable hf₀ hf₁)
    (fun n ↦ integrable_configurationTest_sum (μ n) (hY n) f.continuous.measurable hf₀ hf₁)
  filter_upwards [hBound,(tendsto_order.mp hF).2 (ε/2) (by positivity)] with n hn hSmallF
  let G (U : Set ℂ) (p : Ω n) := (∑ i,U.indicator (1:ℂ→ℝ) (X n p i))+
    (∑ j,U.indicator (1:ℂ→ℝ) (Y n p j))
  let D (p : Ω n) := |(∑ i,S.indicator (1:ℂ→ℝ) (X n p i))-
    (∑ j,S.indicator (1:ℂ→ℝ) (Y n p j))|
  let F (p : Ω n) := |(∑ i,f (X n p i))-(∑ j,f (Y n p j))|
  have hPoint (p : Ω n) : D p≤G T p+F p := by
    let Xs := ∑ i,S.indicator (1:ℂ→ℝ) (X n p i)
    let Ys := ∑ j,S.indicator (1:ℂ→ℝ) (Y n p j)
    let Xf := ∑ i,f (X n p i)
    let Yf := ∑ j,f (Y n p j)
    let Xt := ∑ i,T.indicator (1:ℂ→ℝ) (X n p i)
    let Yt := ∑ j,T.indicator (1:ℂ→ℝ) (Y n p j)
    have he := (abs_sub_le Xs Xf Ys).trans (add_le_add_right (abs_sub_le Xf Yf Ys) _)
    rw [abs_sub_comm Yf Ys] at he
    have hxFit : |Xs-Xf|≤Xt := abs_sum_windowIndicator_sub_le (X n p) hFit
    have hyFit : |Ys-Yf|≤Yt := abs_sum_windowIndicator_sub_le (Y n p) hFit
    change |Xs-Ys|≤(Xt+Yt)+|Xf-Yf|
    calc
      _≤|Xs-Xf|+(|Xf-Yf|+|Ys-Yf|) := he
      _≤Xt+(|Xf-Yf|+Yt) := add_le_add hxFit (add_le_add le_rfl hyFit)
      _=(Xt+Yt)+|Xf-Yf| := by ring
  have hDI : Integrable D (μ n) := ((integrable_configurationWindowCount (μ n) (hX n) hS).sub
    (integrable_configurationWindowCount (μ n) (hY n) hS)).abs
  have hGI : Integrable (G T) (μ n) := (integrable_configurationWindowCount (μ n) (hX n) hT).add
    (integrable_configurationWindowCount (μ n) (hY n) hT)
  have hFI : Integrable F (μ n) :=
    ((integrable_configurationTest_sum (μ n) (hX n) f.continuous.measurable hf₀ hf₁).sub
      (integrable_configurationTest_sum (μ n) (hY n) f.continuous.measurable hf₀ hf₁)).abs
  have hF' : (∫ p,F p ∂μ n)<ε/2 := hSmallF
  have hG' : (∫ p,G T p ∂μ n)≤C*volume.real T := hn T hT (hTSub.trans ball_subset_closedBall)
  have hError : C*volume.real T<ε/4 := calc
    _≤C*η := mul_le_mul_of_nonneg_left hSmall.le hC
    _<(C+1)*η := mul_lt_mul_of_pos_right (lt_add_of_pos_right _ zero_lt_one) hη
    _=ε/4 := by unfold η; field_simp
  change dist (∫ p,D p ∂μ n) 0<ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  calc
    _≤∫ p,G T p+F p ∂μ n := integral_mono hDI (hGI.add hFI) hPoint
    _=(∫ p,G T p ∂μ n)+(∫ p,F p ∂μ n) := integral_add hGI hFI
    _<ε := by linarith

end NHBandPoisson
