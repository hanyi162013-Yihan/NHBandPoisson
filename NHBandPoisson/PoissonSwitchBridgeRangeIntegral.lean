module

public import NHBandPoisson.PoissonSwitchBridgeExtremePairSeries
public import NHBandPoisson.NonnegativePairCDFIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Integrating the joint extreme-value CDF in the position of the
interval gives the expected positive part of the gap to the bridge range. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson.PlanarPoissonSample

def switchBridgeGaussianKernel (x : ℝ) : ℝ :=
  Real.exp (-(2*x^2)/poissonSwitchVarianceRate)

theorem continuous_switchBridgeGaussianKernel : Continuous switchBridgeGaussianKernel := by
  unfold switchBridgeGaussianKernel
  fun_prop

theorem switchBridgeGaussianKernel_nonneg (x : ℝ) : 0 ≤ switchBridgeGaussianKernel x :=
  Real.exp_nonneg _

theorem switchBridgeGaussianKernel_le_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    switchBridgeGaussianKernel y ≤ switchBridgeGaussianKernel x := by
  unfold switchBridgeGaussianKernel
  apply Real.exp_monotone
  apply div_le_div_of_nonneg_right _ poissonSwitchVarianceRate_pos.le
  nlinarith [(sq_le_sq₀ hx (hx.trans hxy)).mpr hxy]

theorem integrable_switchBridgeGaussianKernel : Integrable switchBridgeGaussianKernel := by
  have h := integrable_exp_neg_mul_sq (b:=2/poissonSwitchVarianceRate)
    (div_pos (by norm_num) poissonSwitchVarianceRate_pos)
  convert h using 1
  funext x
  unfold switchBridgeGaussianKernel
  congr 1
  ring

theorem summable_switchBridgeGaussianKernel_nat_mul {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ ↦ switchBridgeGaussianKernel ((n:ℝ)*x)) := by
  let c := -(2*x^2)/poissonSwitchVarianceRate
  have hc : c < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) poissonSwitchVarianceRate_pos
  refine (Real.summable_exp_nat_mul_of_ge (f:=fun n ↦ (n:ℝ)^2) hc (by
    intro n
    simpa only [pow_two] using (show (n:ℝ) ≤ (n:ℝ)*(n:ℝ) by exact_mod_cast Nat.le_mul_self n))).congr ?_
  intro n
  unfold switchBridgeGaussianKernel c
  congr 1
  ring

private theorem tendsto_integral_switchBridgeGaussianKernel_nat_mul {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ ∫ u in 0..((n:ℝ)*x), switchBridgeGaussianKernel u) atTop
      (𝓝 (∫ u in Ioi (0:ℝ), switchBridgeGaussianKernel u)) := by
  let U (n : ℕ) := Ioc (0:ℝ) ((n:ℝ)*x)
  have hMono : Monotone U := fun _ _ h ↦ Ioc_subset_Ioc_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hx.le)
  have hUnion : (⋃ n : ℕ, U n) = Ioi 0 := by
    ext u
    simp only [mem_iUnion,U,mem_Ioc,mem_Ioi]
    constructor
    · rintro ⟨_,hu,_⟩
      exact hu
    · intro hu
      obtain ⟨n,hn⟩ := exists_nat_gt (u/x)
      exact ⟨n,hu,((div_lt_iff₀ hx).mp hn).le⟩
  have h := tendsto_setIntegral_of_monotone (f:=switchBridgeGaussianKernel)
    (fun n : ℕ ↦ (measurableSet_Ioc : MeasurableSet (U n))) hMono
    integrable_switchBridgeGaussianKernel.integrableOn
  rw [hUnion] at h
  refine h.congr fun n ↦ ?_
  exact (intervalIntegral.integral_of_le (by positivity : 0 ≤ (n:ℝ)*x)).symm

set_option maxHeartbeats 10000000 in
theorem integral_poissonSwitchBridgeExtremePairCDF_along_sum {x : ℝ} (hx : 0 < x) :
    (∫ u in 0..x, poissonSwitchBridgeExtremePairCDF u (x-u)) =
      x-2*(∫ u in Ioi (0:ℝ), switchBridgeGaussianKernel u)+
        2*x*(∑' n : ℕ, switchBridgeGaussianKernel (((n+1:ℕ):ℝ)*x)) := by
  let g := switchBridgeGaussianKernel
  let F (k : ℕ) (u : ℝ) := g (u+(k:ℝ)*x)+g (x-u+(k:ℝ)*x)-2*g (((k+1:ℕ):ℝ)*x)
  let U (n : ℕ) (u : ℝ) := 1-∑ k ∈ Finset.range n, F k u
  let μ := volume.restrict (Ioc (0:ℝ) x)
  have hG : Continuous g := continuous_switchBridgeGaussianKernel
  have hF (k : ℕ) : Continuous (F k) := by
    dsimp only [F]
    fun_prop
  have hU (n : ℕ) : Continuous (U n) := continuous_const.sub (continuous_finsetSum _ fun k _ ↦ hF k)
  have hMaj : Summable (fun k : ℕ ↦ 4*g ((k:ℝ)*x)) :=
    (summable_switchBridgeGaussianKernel_nat_mul hx).mul_left 4
  have hBound (k : ℕ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) x) : |F k u| ≤ 4*g ((k:ℝ)*x) := by
    have hK : 0 ≤ (k:ℝ)*x := by positivity
    have h₁ := switchBridgeGaussianKernel_le_of_le hK (show (k:ℝ)*x ≤ u+(k:ℝ)*x by linarith [hu.1])
    have h₂ := switchBridgeGaussianKernel_le_of_le hK (show (k:ℝ)*x ≤ x-u+(k:ℝ)*x by linarith [hu.2])
    have h₃ := switchBridgeGaussianKernel_le_of_le hK (show (k:ℝ)*x ≤ ((k+1:ℕ):ℝ)*x by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hx.le)
    apply abs_le.mpr
    dsimp only [F,g]
    constructor <;> linarith [switchBridgeGaussianKernel_nonneg (u+(k:ℝ)*x),
      switchBridgeGaussianKernel_nonneg (x-u+(k:ℝ)*x),
      switchBridgeGaussianKernel_nonneg (((k+1:ℕ):ℝ)*x),switchBridgeGaussianKernel_nonneg ((k:ℝ)*x)]
  have hAE : ∀ᵐ u ∂μ, u ∈ Ioo (0:ℝ) x := by
    unfold μ
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hLim : ∀ᵐ u ∂μ, Tendsto (fun n ↦ U n u) atTop (𝓝 (poissonSwitchBridgeExtremePairCDF u (x-u))) := by
    filter_upwards [hAE] with u hu
    have hSummable : Summable (fun k ↦ F k u) :=
      hMaj.of_norm_bounded fun k ↦ by rw [Real.norm_eq_abs]; exact hBound k ⟨hu.1.le,hu.2.le⟩
    have he : poissonSwitchBridgeExtremePairCDF u (x-u) = 1-(∑' k, F k u) := by
      have hu₀ : 0 < u := hu.1
      have hv₀ : 0 < x-u := sub_pos.mpr hu.2
      have he := poissonSwitchBridgeAsymmetricExceedance_eq_paired_series hu₀ hv₀
      dsimp only at he
      rw [show u+(x-u) = x by ring] at he
      simp only [poissonSwitchBridgeExtremePairCDF,hu₀,hv₀,and_self,ite_true,he,F,g,switchBridgeGaussianKernel]
    rw [he]
    exact (tendsto_const_nhds (x:=(1:ℝ))).sub hSummable.hasSum.tendsto_sum_nat
  have hD : Tendsto (fun n ↦ ∫ u, U n u ∂μ) atTop
      (𝓝 (∫ u, poissonSwitchBridgeExtremePairCDF u (x-u) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun _ ↦ 1+∑' k : ℕ, 4*g ((k:ℝ)*x)) (fun n ↦ (hU n).measurable.aestronglyMeasurable)
      (integrable_const _) ?_ hLim
    intro n
    filter_upwards [hAE] with u hu
    have hh : |∑ k ∈ Finset.range n, F k u| ≤ ∑' k : ℕ, 4*g ((k:ℝ)*x) := by
      calc
        _ ≤ ∑ k ∈ Finset.range n, |F k u| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range n, 4*g ((k:ℝ)*x) := Finset.sum_le_sum fun k _ ↦ hBound k ⟨hu.1.le,hu.2.le⟩
        _ ≤ _ := hMaj.sum_le_tsum _ fun k _ ↦ mul_nonneg (by norm_num) (switchBridgeGaussianKernel_nonneg _)
    rw [Real.norm_eq_abs]
    unfold U
    have he := abs_add_le (1:ℝ) (-∑ k ∈ Finset.range n, F k u)
    rw [← sub_eq_add_neg,abs_one,abs_neg] at he
    exact he.trans (add_le_add_right hh 1)
  have hFi (k : ℕ) :
      (∫ u in 0..x, F k u) = 2*(∫ u in ((k:ℝ)*x)..(((k+1:ℕ):ℝ)*x), g u)-2*x*g (((k+1:ℕ):ℝ)*x) := by
    have h₁ : Continuous (fun u ↦ g (u+(k:ℝ)*x)) := by fun_prop
    have h₂ : Continuous (fun u ↦ g (x-u+(k:ℝ)*x)) := by fun_prop
    have he : (fun u ↦ g (x-u+(k:ℝ)*x)) = (fun u ↦ g (x+(k:ℝ)*x-u)) := by
      funext u
      congr 1
      ring
    unfold F
    rw [intervalIntegral.integral_sub
      (f:=fun u ↦ g (u+(k:ℝ)*x)+g (x-u+(k:ℝ)*x)) (g:=fun _ ↦ 2*g (((k+1:ℕ):ℝ)*x))
      ((h₁.add h₂).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_add (h₁.intervalIntegrable _ _)
      (h₂.intervalIntegrable _ _),intervalIntegral.integral_comp_add_right,he,
      intervalIntegral.integral_comp_sub_left,intervalIntegral.integral_const,
      zero_add,add_sub_cancel_left,sub_zero,sub_zero,smul_eq_mul]
    rw [show x+(k:ℝ)*x = ((k+1:ℕ):ℝ)*x by push_cast; ring]
    ring
  have hUi (n : ℕ) : (∫ u, U n u ∂μ) =
      x-2*(∫ u in 0..((n:ℝ)*x), g u)+2*x*(∑ k ∈ Finset.range n, g (((k+1:ℕ):ℝ)*x)) := by
    rw [show (∫ u, U n u ∂μ) = ∫ u in 0..x, U n u from
      (intervalIntegral.integral_of_le hx.le).symm]
    unfold U
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_finsetSum _ fun k _ ↦ hF k).intervalIntegrable _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_finsetSum (fun k _ ↦ (hF k).intervalIntegrable _ _)]
    simp only [sub_zero,smul_eq_mul,mul_one,hFi,Finset.sum_sub_distrib,← Finset.mul_sum,mul_assoc]
    rw [intervalIntegral.sum_integral_adjacent_intervals (a:=fun n : ℕ ↦ (n:ℝ)*x)
      (fun k _ ↦ hG.intervalIntegrable _ _)]
    simp only [Nat.cast_zero,zero_mul]
    ring
  have hSum : Summable (fun n : ℕ ↦ g (((n+1:ℕ):ℝ)*x)) :=
    (summable_nat_add_iff (f:=fun n : ℕ ↦ g ((n:ℝ)*x)) 1).mpr
      (summable_switchBridgeGaussianKernel_nat_mul hx)
  have hS := hSum.hasSum.tendsto_sum_nat
  have hI := tendsto_integral_switchBridgeGaussianKernel_nat_mul hx
  have hR := ((tendsto_const_nhds (x:=x)).sub (hI.const_mul 2)).add (hS.const_mul (2*x))
  have hR' := hR.congr fun n ↦ (hUi n).symm
  have hEq := tendsto_nhds_unique hD hR'
  simpa only [intervalIntegral.integral_of_le hx.le,μ,g] using hEq

end NHBandPoisson.PlanarPoissonSample
