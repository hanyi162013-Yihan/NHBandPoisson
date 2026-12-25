module

public import NHBandPoisson.CrossoverCenterCanonicalInvariance
public import NHBandPoisson.CrossoverCenterContinuousDividedDensity
public import Mathlib.Topology.MetricSpace.Algebra
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The finite factorial densities converge locally uniformly and in
integrated mass on bounded Borel windows. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "Z[" k "]" => Fin (k+1)→ℂ

private def crossoverCenterVandermondeWeight (k : ℕ) (ξ : Z[k]) : ℝ :=
  ‖(Matrix.vandermonde ξ).det‖^2/(Real.pi^(k+1)*∏ i : Fin (k+1),(i.val.factorial:ℝ))

private theorem continuous_crossoverCenterVandermondeWeight (k : ℕ) :
    Continuous (crossoverCenterVandermondeWeight k) := by
  have hV : Continuous (Matrix.vandermonde : Z[k]→Matrix (Fin (k+1)) (Fin (k+1)) ℂ) :=
    continuous_matrix fun i j ↦ (continuous_apply i).pow j.val
  exact (hV.matrix_det.norm.pow 2).div_const _

theorem continuous_crossoverCenterCanonicalFactorialDensity (k : ℕ) {τ : ℝ} (hτ : 0<τ) :
    Continuous (crossoverCenterCanonicalFactorialDensity k hτ) := by
  have hEq : crossoverCenterCanonicalFactorialDensity k hτ =
      fun ξ ↦ crossoverCenterVandermondeWeight k ξ*(crossoverCenterCanonicalLimit k hτ ξ).re := by
    funext ξ
    unfold crossoverCenterCanonicalFactorialDensity crossoverCenterFactorialDensity crossoverCenterVandermondeWeight
    ring
  rw [hEq]
  exact (continuous_crossoverCenterVandermondeWeight k).mul (continuous_crossoverCenterCanonicalLimit_re k hτ)

theorem crossoverCenterFiniteFactorialDensity_nonneg (k l p : ℕ) (ξ : Z[k]) :
    0≤crossoverCenterFiniteFactorialDensity k l p ξ := by
  unfold crossoverCenterFiniteFactorialDensity crossoverCenterFactorialDensity crossoverCenterFiniteResponse
    crossoverSpatialFiniteDividedHaarTest ginibreMicroscopicDividedScale
  dsimp only
  positivity

theorem tendstoLocallyUniformly_crossoverCenterFiniteFactorialDensity
    (k : ℕ) (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    {τ : ℝ} (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    TendstoLocallyUniformly (fun n ↦ crossoverCenterFiniteFactorialDensity k (l n) (W n-(k+1)))
      (crossoverCenterCanonicalFactorialDensity k hτ) atTop := by
  let v := crossoverCenterVandermondeWeight k
  let p n := W n-(k+1)
  let V n := crossoverCenterFiniteResponse k (l n) (p n) (crossoverCenterFiniteResponseOrdering k (l n) (p n))
  let C (ξ : Z[k]) := (crossoverCenterCanonicalLimit k hτ ξ).re
  have hv : TendstoLocallyUniformly (fun _ : ℕ ↦ v) v atTop := by
    rw [Metric.tendstoLocallyUniformly_iff]
    intro ε hε x
    exact ⟨univ,univ_mem,.of_forall fun n y hy ↦ by simp [hε]⟩
  have hV : TendstoLocallyUniformly V C atTop :=
    tendstoLocallyUniformly_crossoverCenterFiniteResponse k l W hl hW hτ hRatio
  have h := hv.mul₀ hV (continuous_crossoverCenterVandermondeWeight k) (continuous_crossoverCenterCanonicalLimit_re k hτ)
  have hEq (n : ℕ) (ξ : Z[k]) : v ξ*V n ξ=crossoverCenterFiniteFactorialDensity k (l n) (p n) ξ := by
    unfold v V crossoverCenterVandermondeWeight crossoverCenterFiniteFactorialDensity crossoverCenterFactorialDensity
    ring
  have hEq' (ξ : Z[k]) : v ξ*C ξ=crossoverCenterCanonicalFactorialDensity k hτ ξ := by
    unfold v C crossoverCenterVandermondeWeight crossoverCenterCanonicalFactorialDensity crossoverCenterFactorialDensity
    ring
  exact (h.congr hEq).congr_right hEq'

set_option maxHeartbeats 9200000 in
theorem tendsto_crossoverCenterMicroscopicFactorialIntensity_apply
    (k : ℕ) (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    {τ : ℝ} (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    {E : Set Z[k]} (hE : MeasurableSet E) (hB : Bornology.IsBounded E) :
    Tendsto (fun n ↦ crossoverCenterMicroscopicFactorialIntensity k (l n) (W n) E) atTop
      (𝓝 (ENNReal.ofReal (∫ ξ in E,crossoverCenterCanonicalFactorialDensity k hτ ξ))) := by
  let p n := W n-(k+1)
  let μ := (volume : Measure Z[k]).restrict E
  let F n := crossoverCenterFiniteFactorialDensity k (l n) (p n)
  let C := crossoverCenterCanonicalFactorialDensity k hτ
  let Q n := crossoverCenterMicroscopicFactorialIntensity k (l n) (W n)
  have hp : Tendsto p atTop atTop := tendsto_atTop.2 fun b ↦
    (hW.eventually_ge_atTop (b+k+1)).mono fun n hn ↦ by unfold p; omega
  have hWeq : ∀ᶠ n in atTop,(k+1)+p n=W n :=
    (hW.eventually_ge_atTop (k+1)).mono fun n hn ↦ Nat.add_sub_of_le hn
  have hRatio' : Tendsto (fun n ↦ (l n+1:ℝ)/(((k+1)+p n:ℕ):ℝ)) atTop (𝓝 τ) :=
    hRatio.congr' (hWeq.mono fun n hn ↦ by simp only [hn])
  have hMass := eventually_lintegral_crossoverCenterMicroscopicFactorialIntensity k l p hl hp hτ hRatio' hE hB
  have hLim := tendstoLocallyUniformly_crossoverCenterFiniteFactorialDensity k l W hl hW hτ hRatio
  obtain ⟨r,hr⟩ := hB.subset_closedBall (0:Z[k])
  let K := Metric.closedBall (0:Z[k]) r
  have hK : IsCompact K := isCompact_closedBall _ _
  have hC : Continuous C := continuous_crossoverCenterCanonicalFactorialDensity k hτ
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hC.continuousOn
  let M₀ := |M|+1
  have hUni := (Metric.tendstoUniformlyOn_iff.mp
    ((tendstoLocallyUniformly_iff_forall_isCompact.mp hLim) K hK)) 1 zero_lt_one
  have hBD : ∀ᶠ n in atTop,∀ᵐ ξ ∂μ,‖F n ξ‖≤M₀ := by
    filter_upwards [hUni] with n hn
    filter_upwards [ae_restrict_mem hE (μ:=(volume:Measure Z[k]))] with ξ hξ
    have hNear : ‖F n ξ-C ξ‖<1 := by
      have h := hn ξ (hr hξ)
      change dist (C ξ) (F n ξ)<1 at h
      rwa [dist_comm,dist_eq_norm] at h
    calc
      _ ≤ ‖F n ξ-C ξ‖+‖C ξ‖ := norm_le_norm_sub_add _ _
      _ ≤ M₀ := by unfold M₀; linarith [hM ξ (hr hξ),le_abs_self M]
  have hFMeas : ∀ᶠ n in atTop,Continuous (F n) := by
    filter_upwards [hl.eventually_ge_atTop 2,hp.eventually_ge_atTop (schurFlagRegularityMinWidth (k+1))]
      with n hn hn'
    have hCont := continuous_crossoverCenterFiniteResponse k (l n) (p n) (by omega)
      (hn'.trans (Nat.le_add_left _ _))
    have hEq : F n = fun ξ ↦ crossoverCenterVandermondeWeight k ξ*
        crossoverCenterFiniteResponse k (l n) (p n) (crossoverCenterFiniteResponseOrdering k (l n) (p n)) ξ := by
      funext ξ
      unfold F crossoverCenterFiniteFactorialDensity crossoverCenterFactorialDensity crossoverCenterVandermondeWeight
      ring
    rw [hEq]
    exact (continuous_crossoverCenterVandermondeWeight k).mul hCont
  let : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hr).trans_lt hK.measure_lt_top⟩
  have hInt : ∀ᶠ n in atTop,Integrable (F n) μ := by
    filter_upwards [hFMeas,hBD] with n h₁ h₂
    exact (integrable_const M₀).mono' h₁.aestronglyMeasurable h₂
  have hIntegral : Tendsto (fun n ↦ ∫ ξ,F n ξ ∂μ) atTop (𝓝 (∫ ξ,C ξ ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence _ (hFMeas.mono fun _ h ↦ h.aestronglyMeasurable)
      hBD (integrable_const M₀) (.of_forall fun ξ ↦ hLim.tendstoLocallyUniformlyOn.tendsto_at (mem_univ ξ))
  refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hIntegral).congr' ?_
  filter_upwards [hWeq,hMass,hInt] with n hn hm hi
  let g := E.indicator (1:Z[k]→ℝ≥0∞)
  have hg : Measurable g := measurable_const.indicator hE
  have hgs (x : Z[k]) (hx : x∉E) : g x=0 := indicator_of_notMem hx _
  have he := hm g hg hgs
  have hg' : (∫⁻ ξ,g ξ ∂crossoverCenterMicroscopicFactorialIntensity k (l n) ((k+1)+p n)) =
      Q n E := by
    unfold g Q
    rw [hn,lintegral_indicator hE]
    simp only [Pi.one_apply,lintegral_one,Measure.restrict_apply_univ]
  rw [hg'] at he
  have hId (x : Z[k]) : g x*ENNReal.ofReal (F n x)=(E.indicator (fun ξ ↦ ENNReal.ofReal (F n ξ))) x := by
    by_cases hx : x∈E <;> simp [g,hx]
  change Q n E=(∫⁻ ξ,g ξ*ENNReal.ofReal (F n ξ)) at he
  rw [show (fun ξ ↦ g ξ*ENNReal.ofReal (F n ξ))=
    E.indicator (fun ξ ↦ ENNReal.ofReal (F n ξ)) from funext hId,lintegral_indicator hE] at he
  have hEq := ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun ξ ↦ crossoverCenterFiniteFactorialDensity_nonneg k (l n) (p n) ξ)
  exact hEq.trans he.symm

end NHBandPoisson
