module

public import NHBandPoisson.CrossoverCenterWindowDensities
public import NHBandPoisson.CrossoverCenterWindowCountLimit
public import NHBandPoisson.CrossoverWindowThinningCauchy

/-! Total-variation convergence of the critical spectral configuration on
any bounded Borel window at the spectral center. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

private theorem exists_crossoverCenterWindowState_powCountBound
    (l k : ℕ→ℕ) (hk : Tendsto k atTop atTop) {τ r : ℝ} (hτ : 0<τ) (hr : 0<r)
    (hShape : ∀ᶠ n in atTop,3≤l n+1 ∧ ((l n+1:ℕ):ℝ)≤(τ+1)*(k n+1:ℝ))
    {B : Set ℂ} (hB : MeasurableSet B) (hSub : B⊆closedBall 0 r) :
    let W n := 1+k n
    let s n := Real.sqrt ((l n+1:ℝ)*(W n:ℝ))
    let μ n := bandWindowStateLaw (matrixLaw (W n) (l n+1)) (s n) 0 B
    ∃ C : ℝ,∀ n,Integrable (fun p : WindowConfigurationState ↦ (5:ℝ)^p.1) (μ n) ∧
      (∫ p : WindowConfigurationState,(5:ℝ)^p.1 ∂μ n)≤C := by
  intro W s μ
  obtain ⟨M,hM,H⟩ := proposition17_2_expCount (T:=τ+1) (by positivity) hr
    (Real.log_nonneg (by norm_num : (1:ℝ)≤5)) l k hk hShape
  refine ⟨M.toReal,fun n ↦ ?_⟩
  let f (p : WindowConfigurationState) := (5:ℝ)^p.1
  let D := crossoverCenterMicroscopicDisk (l n) (k n) r
  let Z (A : BandMatrix (W n) (l n+1)) (j : BandEigenvalueIndex (W n) (l n+1)) :=
    (s n:ℂ)*(orderedEigenvalues A j-0)
  let Y (A : BandMatrix (W n) (l n+1)) := FinitePlanarPoisson.windowState B (Z A)
  have hY : Measurable Y := (FinitePlanarPoisson.measurable_windowState hB).comp (measurable_scaledBandEigenvalues (s n) 0)
  have hf : Measurable f := (measurable_of_countable (fun q : ℕ ↦ (5:ℝ)^q)).comp measurable_fst
  have hBound : (∫⁻ p,ENNReal.ofReal (f p) ∂μ n)≤M := by
    change (∫⁻ p,ENNReal.ofReal (f p) ∂(matrixLaw (W n) (l n+1)).map Y)≤M
    rw [lintegral_map hf.ennreal_ofReal hY]
    refine (lintegral_mono fun A ↦ ?_).trans (H n D isClosed_closedBall.measurableSet subset_rfl)
    apply ENNReal.ofReal_le_ofReal
    have hCount : (Y A).1≤eigenvalueCountIn A D := by
      rw [FinitePlanarPoisson.windowState_count]
      exact scaledBandWindowCount_le_crossoverCenterDiskCount (l n) (k n) hr hSub A
    unfold f
    rw [mul_comm (Real.log 5),Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<5)]
    exact pow_le_pow_right₀ (by norm_num) hCount
  have hInt : Integrable f (μ n) := (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
    (.of_forall fun _ ↦ by unfold f; positivity)).mp (ne_top_of_le_ne_top hM hBound)
  refine ⟨hInt,?_⟩
  have he := ofReal_integral_eq_lintegral_ofReal hInt (.of_forall fun _ ↦ by unfold f; positivity)
  rw [← he] at hBound
  have h₀ : 0≤∫ p,f p ∂μ n := integral_nonneg fun _ ↦ by unfold f; positivity
  have h := ENNReal.toReal_mono hM hBound
  rwa [ENNReal.toReal_ofReal h₀] at h

def crossoverCenterWindowFiniteDensityFamily (l W : ℕ) (j : ℕ) : (Fin j→ℂ)→ℝ :=
  match j with
  | 0 => 1
  | j+1 => crossoverCenterFiniteFactorialDensity j l (W-(j+1))

def crossoverCenterWindowCanonicalDensityFamily {τ : ℝ} (hτ : 0<τ) (j : ℕ) : (Fin j→ℂ)→ℝ :=
  match j with
  | 0 => 1
  | j+1 => crossoverCenterCanonicalFactorialDensity j hτ

set_option maxHeartbeats 8500000 in
theorem crossoverCenterWindowFactorialData
    (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    {τ : ℝ} (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(((1+k n:ℕ):ℝ))) atTop (𝓝 τ))
    {B : Set ℂ} (hB : MeasurableSet B) (hBound : Bornology.IsBounded B) :
    let W n := 1+k n
    let s n := Real.sqrt ((l n+1:ℝ)*(W n:ℝ))
    let μ n := bandWindowStateLaw (matrixLaw (W n) (l n+1)) (s n) 0 B
    let F n := crossoverCenterWindowFiniteDensityFamily (l n) (W n)
    let G := crossoverCenterWindowCanonicalDensityFamily hτ
    (∀ j>0,∀ᶠ n in atTop,HasWindowFactorialDensityAt (μ n) (volume.restrict B) j (F n j)) ∧
    (∀ j>0,Integrable (G j) (windowTupleMeasure (volume.restrict B) j)) ∧
    (∀ j>0,Tendsto (fun n ↦ ∫ x,|F n j x-G j x| ∂windowTupleMeasure (volume.restrict B) j) atTop (𝓝 0)) ∧
    ∃ C : ℝ,∀ n,Integrable (fun p : WindowConfigurationState ↦ (5:ℝ)^p.1) (μ n) ∧
      (∫ p : WindowConfigurationState,(5:ℝ)^p.1 ∂μ n)≤C := by
  intro W s μ F G
  have hWidth : Tendsto W atTop atTop := tendsto_atTop_mono (fun _ ↦ Nat.le_add_left _ _) hk
  obtain ⟨r₀,hr₀⟩ := hBound.subset_closedBall (0:ℂ)
  let r := max r₀ 1
  have hr : 0<r := zero_lt_one.trans_le (le_max_right _ _)
  have hSub : B⊆closedBall 0 r := hr₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hShape : ∀ᶠ n in atTop,3≤l n+1 ∧ ((l n+1:ℕ):ℝ)≤(τ+1)*(k n+1:ℝ) := by
    filter_upwards [hl.eventually_ge_atTop 2,hRatio.eventually_le_const (lt_add_one τ)] with n hln hn
    refine ⟨by omega,?_⟩
    apply (div_le_iff₀ (by positivity : 0<(k n+1:ℝ))).mp
    simpa only [Nat.cast_add,Nat.cast_one,add_comm] using hn
  refine ⟨?_,?_,?_,exists_crossoverCenterWindowState_powCountBound l k hk hτ hr hShape hB hSub⟩
  · intro j hj
    cases j with
    | zero => omega
    | succ j =>
      filter_upwards [hl.eventually_ge_atTop 2,hWidth.eventually_ge_atTop
        (max (j+1) (schurFlagRegularityMinWidth (j+1)))] with n hn hnW
      have hEq : j+1+(W n-(j+1))=W n := Nat.add_sub_of_le ((le_max_left _ _).trans hnW)
      have hReg : schurFlagRegularityMinWidth (j+1)≤j+1+(W n-(j+1)) := by
        rw [hEq]
        exact (le_max_right _ _).trans hnW
      have hCont := continuous_crossoverCenterFiniteFactorialDensity j (l n) (W n-(j+1)) (by omega) hReg
      have hD := crossoverCenterMicroscopicFactorialIntensity_eq_withDensity j (l n) (W n-(j+1))
      rw [hEq] at hD
      exact bandWindowStateLaw_hasWindowFactorialDensityAt_of_withDensity
        (matrixLaw (W n) (l n+1)) (s n) 0 hB (F n (j+1)) hCont.measurable
        (crossoverCenterFiniteFactorialDensity_nonneg j (l n) (W n-(j+1))) hD
  · intro j hj
    cases j with
    | zero => omega
    | succ j =>
      let E := windowTupleSet B (j+1)
      let K := windowTupleSet (closedBall (0:ℂ) r) (j+1)
      have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
      have hEK : E⊆K := fun _ hx i hi ↦ hSub (hx i hi)
      have hG := continuous_crossoverCenterCanonicalFactorialDensity j hτ
      let σ : Measure ℂ := volume.restrict B
      let ψ := windowTupleMeasure σ (j+1)
      let : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top
        (isCompact_closedBall (0:ℂ) r).measure_lt_top.ne (measure_mono hSub))
      let : IsFiniteMeasure ψ := inferInstanceAs (IsFiniteMeasure (Measure.pi (fun _ : Fin (j+1) ↦ σ)))
      obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
      have hA : ∀ᵐ ξ ∂ψ,ξ∈K := by
        change ∀ᵐ ξ ∂windowTupleMeasure (volume.restrict B) (j+1),ξ∈K
        rw [windowTupleMeasure_restrict_volume]
        exact (ae_restrict_mem (measurableSet_windowTupleSet hB (j+1))).mono fun ξ hξ ↦ hEK hξ
      exact Integrable.of_bound hG.aestronglyMeasurable M (hA.mono fun ξ hξ ↦ hM ξ hξ)
  · intro j hj
    cases j with
    | zero => omega
    | succ j =>
      exact tendsto_integral_abs_crossoverCenterWindowDensityDefect j l W hl hWidth hτ hRatio hB hBound


theorem exists_crossoverCenterWindowConfigurationLimit
    (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    {τ : ℝ} (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(((1+k n:ℕ):ℝ))) atTop (𝓝 τ))
    {B : Set ℂ} (hB : MeasurableSet B) (hBound : Bornology.IsBounded B) :
    let W n := 1+k n
    let s n := Real.sqrt ((l n+1:ℝ)*(W n:ℝ))
    ∃ ν : ProbabilityMeasure PlanarVagueMeasure,
      Tendsto (fun n ↦ tvDist
        ((bandWindowStateLaw (matrixLaw (W n) (l n+1)) (s n) 0 B).map FinitePlanarPoisson.configuration)
        (ν:Measure PlanarVagueMeasure)) atTop (𝓝 0) := by
  intro W s
  let μ n := bandWindowStateLaw (matrixLaw (W n) (l n+1)) (s n) 0 B
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦
    bandWindowStateLaw_isProbabilityMeasure (matrixLaw (W n) (l n+1)) (s n) 0 hB
  obtain ⟨hR,hS,hL1,C,hC⟩ := crossoverCenterWindowFactorialData l k hl hk hτ hRatio hB hBound
  exact exists_windowConfiguration_tvDist_tendsto_zero_of_factorialDensities
    (volume.restrict B) μ (fun n ↦ crossoverCenterWindowFiniteDensityFamily (l n) (W n))
    (crossoverCenterWindowCanonicalDensityFamily hτ) hR hS hL1 (fun n ↦ (hC n).1) (fun n ↦ (hC n).2)

end NHBandPoisson
