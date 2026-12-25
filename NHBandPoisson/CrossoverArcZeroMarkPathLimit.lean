module

public import NHBandPoisson.CrossoverArcBridgeMeshBorderZero
public import NHBandPoisson.CrossoverArcSampledPathTests
public import NHBandPoisson.CrossoverArcEulerCouplingRescale
public import NHBandPoisson.CrossoverArcCenterSourceScale

/-! At zero mark the bordered determinant splits into two scalar Riemann sums.
Uniform convergence of paths controls the perturbations of both sums. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace NHBandPoisson

local notation "PC" => C(unitInterval,ℂ)

private theorem tendsto_arc_mesh_sum_of_uniform_error
    (N : ℕ→ℕ) (f g : ℕ→ℕ→ℂ) (b : ℂ) (e : ℕ→ℝ) (he : Tendsto e atTop (𝓝 0))
    (hfg : ∀ n j, ‖f n j-g n j‖≤e n)
    (h : Tendsto (fun n ↦ ((1/(N n+1):ℝ):ℂ)*∑ j ∈ Finset.range (N n+1),g n j) atTop (𝓝 b)) :
    Tendsto (fun n ↦ ((1/(N n+1):ℝ):ℂ)*∑ j ∈ Finset.range (N n+1),f n j) atTop (𝓝 b) := by
  let err (n : ℕ) := ((1/(N n+1):ℝ):ℂ)*∑ j ∈ Finset.range (N n+1),(f n j-g n j)
  have hErr : Tendsto err atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ he
    filter_upwards with n
    have hN : 0<(N n+1:ℝ) := by positivity
    have hSum := (norm_sum_le (Finset.range (N n+1)) (fun j ↦ f n j-g n j)).trans
      (Finset.sum_le_sum (fun j _ ↦ hfg n j))
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hSum
    dsimp only [err]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (1/(N n+1:ℝ))*((N n+1:ℝ)*e n) := mul_le_mul_of_nonneg_left hSum (by positivity)
      _ = _ := by field_simp
  simpa only [err,Finset.sum_sub_distrib,mul_sub,sub_add_cancel,zero_add] using hErr.add h

theorem tendsto_crossoverArcSampledPathBorder_zero (d : ℝ)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) {x : ℕ→PC×PC} {x₀ : PC×PC}
    (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun n ↦ crossoverArcSampledPathBorder 0 0 d (x n) (N n)) atTop
      (𝓝 (crossoverArcPathResponse 0 0 d x₀)) := by
  let p₀ (t : ℝ) := x₀.1 (projIcc 0 1 zero_le_one t)
  let q (t : ℝ) := x₀.2 (projIcc 0 1 zero_le_one t)
  let p (t : ℝ) := crossoverArcIntervalMark d t*p₀ t
  have hp₀ : Continuous p₀ := x₀.1.continuous.comp continuous_projIcc
  have hq : Continuous q := x₀.2.continuous.comp continuous_projIcc
  have hp : Measurable p := (measurable_crossoverArcIntervalMark d).mul hp₀.measurable
  have hpc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt p t := by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1)),
      ae_restrict_of_ae (Measure.ae_ne (volume:Measure ℝ) d)] with t ht htd
    exact (continuousAt_crossoverArcIntervalMark_of_pos ht.1 htd).mul hp₀.continuousAt
  have hpB (t : ℝ) : ‖p t‖≤‖x₀.1‖ := by
    rw [show p t=crossoverArcIntervalMark d t*p₀ t from rfl,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_crossoverArcIntervalMark_le_one d t)).trans
      (x₀.1.norm_coe_le_norm _)
  have hP := (tendsto_crossoverArcMeshLeftRule p hp (fun t _ ↦ hpB t) hpc).comp hN
  have hQ := (tendsto_crossoverArcMeshLeftRule q hq.measurable (fun _ _ ↦ x₀.2.norm_coe_le_norm _)
    (Eventually.of_forall fun _ ↦ hq.continuousAt)).comp hN
  let t n j := crossoverArcMeshTime (N n) j
  let f n j := crossoverArcSampledPathFields d (x n) (t n j)
  have h₁ := ((continuous_fst.tendsto x₀).comp hx).sub_const x₀.1
  have h₂ := ((continuous_snd.tendsto x₀).comp hx).sub_const x₀.2
  simp only [sub_self] at h₁ h₂
  have hF := tendsto_arc_mesh_sum_of_uniform_error N (fun n j ↦ (f n j).1) (fun n j ↦ p (t n j)) _
    (fun n ↦ ‖(x n).1-x₀.1‖) (by simpa using h₁.norm) (by
      intro n j
      change ‖crossoverArcIntervalMark d (t n j)*(x n).1 _-crossoverArcIntervalMark d (t n j)*x₀.1 _‖≤_
      rw [← mul_sub,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_crossoverArcIntervalMark_le_one _ _)).trans
        (((x n).1-x₀.1).norm_coe_le_norm _)) (by simpa only [Function.comp_def,t,Complex.real_smul] using hP)
  have hG := tendsto_arc_mesh_sum_of_uniform_error N (fun n j ↦ (f n j).2) (fun n j ↦ q (t n j)) _
    (fun n ↦ ‖(x n).2-x₀.2‖) (by simpa using h₂.norm) (fun n _ ↦ ((x n).2-x₀.2).norm_coe_le_norm _)
    (by simpa only [Function.comp_def,t,Complex.real_smul] using hQ)
  change Tendsto _ atTop (𝓝 (crossoverArcBipartiteResponse 0 0 p q))
  rw [crossoverArcBipartiteResponse_zero_eq_product p q
    (intervalIntegrable_crossoverArcIntervalMark_mul d p₀ hp₀ 1) (hq.intervalIntegrable 0 1)]
  simp only [crossoverArcSampledPathBorder,det_crossoverArcEulerCausalBorder_zero]
  exact hF.mul hG

theorem continuous_crossoverArcPathResponse_center {τ : ℝ} (hτ : 0<τ) (w : ℂ) (d : ℝ) :
    Continuous (crossoverArcPathResponse (crossoverArcCenterCoupling τ w).1
      (crossoverArcCenterCoupling τ w).2 d) := by
  by_cases hw : w=0
  · subst w
    simp only [crossoverArcCenterCoupling,map_zero,mul_zero]
    exact continuous_crossoverArc_limit_of_moving_paths
      (F:=fun n x ↦ crossoverArcSampledPathBorder 0 0 d x n)
      (fun a _ _ ha hx ↦ tendsto_crossoverArcSampledPathBorder_zero d a ha hx)
  · apply continuous_crossoverArcPathResponse
    rw [crossoverArcCenterCoupling_mul hτ.le]
    exact_mod_cast (mul_ne_zero (by positivity : 3*τ/2≠0) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)))

theorem tendsto_crossoverArcSampledPathBorder_center {τ : ℝ} (hτ : 0<τ)
    {u : ℕ→ℝ} (hu : Tendsto u atTop (𝓝 τ)) (w : ℂ) (d : ℝ)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) {x : ℕ→PC×PC} {x₀ : PC×PC}
    (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun n ↦ crossoverArcSampledPathBorder (crossoverArcCenterCoupling (u n) w).1
      (crossoverArcCenterCoupling (u n) w).2 d (x n) (N n)) atTop
      (𝓝 (crossoverArcPathResponse (crossoverArcCenterCoupling τ w).1
        (crossoverArcCenterCoupling τ w).2 d x₀)) := by
  by_cases hw : w=0
  · subst w
    simpa only [crossoverArcCenterCoupling,map_zero,mul_zero] using
      tendsto_crossoverArcSampledPathBorder_zero d N hN hx
  · have hc := ((continuous_crossoverArcCenterCoupling w).tendsto τ).comp hu
    apply tendsto_crossoverArcSampledPathBorder_varyingCoupling _
      ((continuous_fst.tendsto _).comp hc) ((continuous_snd.tendsto _).comp hc) d N hN hx
    rw [crossoverArcCenterCoupling_mul hτ.le]
    exact_mod_cast (mul_ne_zero (by positivity : 3*τ/2≠0) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)))

theorem crossoverArcPathResponse_centerCoupling_eq_balanced_allMarks
    {τ : ℝ} (hτ : 0<τ) (w : ℂ) (d : ℝ) (x : PC×PC) :
    crossoverArcPathResponse (crossoverArcCenterCoupling τ w).1 (crossoverArcCenterCoupling τ w).2 d x =
      crossoverArcPathResponse ((Real.sqrt (3*τ/2):ℂ)*w) ((Real.sqrt (3*τ/2):ℂ)*starRingEnd ℂ w) d x := by
  by_cases hw : w=0
  · simp [hw,crossoverArcCenterCoupling]
  · exact crossoverArcPathResponse_centerCoupling_eq_balanced hτ hw d x

end NHBandPoisson
