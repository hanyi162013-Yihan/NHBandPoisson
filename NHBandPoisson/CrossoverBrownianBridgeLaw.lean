module

public import NHBandPoisson.CrossoverBrownianBridgeTilt
public import NHBandPoisson.QuadraticRingBridgePathLimit

/-! The Brownian bridge used in the rank-one crossover can be realized
by scaling the existing centered bridge path. Its Gaussian marginals
include arbitrary times and endpoints. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology MatrixOrder

namespace NHBandPoisson

local notation "P" => C(unitInterval, ℝ)

theorem posSemidef_crossoverBridgeCovariance {n : ℕ} (u : Fin n → unitInterval)
    {T : ℝ} (hT : 0≤T) : (crossoverBridgeCovariance T u).PosSemidef := by
  let L (j : ℕ) := j+1
  let j (m : ℕ) (i : Fin n) := quadraticRingLowerSite (L m) (Nat.succ_pos m) (u i)
  let A (m : ℕ) := quadraticRingPrefixCovariance 0 1 (j m) (Real.sqrt (1/(L m:ℝ)))
  let B := crossoverBridgeCovariance (3/2) u
  have hL : Tendsto L atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with m hm
    exact hm.trans (Nat.le_succ _)
  have hCast : Tendsto (fun m ↦ (L m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL
  have hInv : Tendsto (fun m ↦ ((L m:ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hCast
  have hj (i : Fin n) : Tendsto (fun m ↦ ((j m i).val:ℝ)/(L m:ℝ)) atTop (𝓝 (u i:ℝ)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hInv.eventually (Iio_mem_nhds hε)] with m hm
    exact (dist_quadraticRingLowerSiteTime_le (L m) (Nat.succ_pos m) (u i)).trans_lt hm
  have hA (m : ℕ) : (A m).PosSemidef :=
    posSemidef_quadraticRingPrefixCovariance (δ:=1) le_rfl zero_lt_one le_rfl (by norm_num)
      zero_lt_one (j m) _
  have hE (i k : Fin n) : Tendsto (fun m ↦ A m i k) atTop (𝓝 (B i k)) := by
    have h := tendsto_scaled_covariance_quadraticRingPrefix (q:=0) (δ:=1) le_rfl zero_lt_one le_rfl
      (by norm_num) L hL (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun m ↦ j m i) (fun m ↦ j m k) (hj i) (hj k)
    have hB : unitIntervalBridgeCovarianceKernel (u i) (u k)/(2*(1-(0:ℝ))/3)=B i k := by
      unfold B crossoverBridgeCovariance
      simp only [Matrix.of_apply]
      ring
    rw [hB] at h
    refine h.congr fun m ↦ ?_
    unfold A
    rw [quadraticRingPrefixCovariance_eq_cov (δ:=1) le_rfl zero_lt_one le_rfl (by norm_num) zero_lt_one,
      Real.sq_sqrt (div_nonneg zero_le_one (Nat.cast_nonneg _))]
  have hB : B.PosSemidef := Matrix.posSemidef_is_closed.mem_of_tendsto
    (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr (hE i)) (Eventually.of_forall hA)
  have he : (2*T/3) • B=crossoverBridgeCovariance T u := by
    ext i j
    simp only [B,crossoverBridgeCovariance,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul]
    ring
  rw [← he]
  exact hB.smul (by positivity)

private theorem map_multivariateGaussian_zero_real_smul {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.PosSemidef) {c : ℝ} (hc : 0≤c) :
    (multivariateGaussian (0:EuclideanSpace ℝ I) A).map (fun x ↦ c • x)=
      multivariateGaussian 0 (c^2 • A) := by
  have hS : CFC.sqrt (c^2 • A)=c • CFC.sqrt A := by
    apply CFC.sqrt_unique _ (smul_nonneg hc (CFC.sqrt_nonneg A))
    rw [Matrix.mul_smul,Matrix.smul_mul,smul_smul,CFC.sqrt_mul_sqrt_self A hA.nonneg,pow_two]
  unfold multivariateGaussian
  simp only [zero_add,hS]
  have hm : Measurable (fun x : EuclideanSpace ℝ I ↦ c • x) := (continuous_id.const_smul c).measurable
  rw [Measure.map_map hm (Matrix.toEuclideanCLM (𝕜:=ℝ) (CFC.sqrt A)).continuous.measurable]
  congr 1
  funext x
  apply WithLp.ofLp_injective
  simp only [Function.comp_apply,WithLp.ofLp_smul,Matrix.ofLp_toEuclideanCLM,Matrix.smul_mulVec]

def crossoverBrownianBridgePathLaw (T : ℝ) : ProbabilityMeasure P :=
  (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
    (fun f : P ↦ Real.sqrt (2*T/3) • f)

theorem hasCrossoverBrownianBridgeMarginals_pathLaw {T : ℝ} (hT : 0≤T) :
    HasCrossoverBrownianBridgeMarginals T (crossoverBrownianBridgePathLaw T) := by
  intro n u
  let c := Real.sqrt (2*T/3)
  let E := EuclideanSpace ℝ (Fin (n+1))
  let A := crossoverBridgeCovariance (3/2) u
  let μ := quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one
  let G (f : P) (i : Fin (n+1)) := f (u i)
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+1) ↦ ℝ)
  let S (f : P) := c • f
  have hG : Measurable G := (continuous_pi fun i ↦ continuous_eval_const (u i)).measurable
  have hS : Measurable S := (continuous_id.const_smul c).measurable
  have hG₀ := quadraticRingBrownianBridgePathLaw_marginals 0 le_rfl zero_lt_one n u
  have hRaw := congrArg (fun ρ : ProbabilityMeasure (Fin (n+1) → ℝ) ↦ (ρ:Measure (Fin (n+1) → ℝ))) hG₀
  simp only [ProbabilityMeasure.toMeasure_map,zeroMeanMultivariateGaussianLaw] at hRaw
  have hA : (Matrix.of fun i j ↦ unitIntervalBridgeCovarianceKernel (u i) (u j)/(2*(1-(0:ℝ))/3))=A := by
    ext i j
    simp only [A,crossoverBridgeCovariance,Matrix.of_apply]
    ring
  rw [hA] at hRaw
  change (μ : Measure P).map G=(multivariateGaussian (0:E) A).map e at hRaw
  have hBase : (μ : Measure P).map (e.symm ∘ G)=multivariateGaussian (0:E) A := by
    rw [← Measure.map_map e.symm.continuous.measurable hG,hRaw,
      Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
    simp only [e.symm_comp_self,Measure.map_id]
  refine ⟨posSemidef_crossoverBridgeCovariance u hT,?_⟩
  have hCalc : c^2 • A=crossoverBridgeCovariance T u := by
    rw [show c^2=2*T/3 by exact Real.sq_sqrt (by positivity)]
    ext i j
    simp only [A,crossoverBridgeCovariance,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul]
    ring
  have hES : (e.symm ∘ G) ∘ S = (fun x : E ↦ c • x) ∘ (e.symm ∘ G) := by
    funext f
    change e.symm (G (c • f))=c • e.symm (G f)
    rw [← map_smul]
    congr 1
  have hc : Measurable (fun x : E ↦ c • x) := (continuous_id.const_smul c).measurable
  change ((μ : Measure P).map S).map (e.symm ∘ G)=_
  rw [Measure.map_map (e.symm.continuous.measurable.comp hG) hS,hES,
    ← Measure.map_map hc
      (e.symm.continuous.measurable.comp hG),hBase,
    map_multivariateGaussian_zero_real_smul (posSemidef_crossoverBridgeCovariance u (by norm_num))
      (Real.sqrt_nonneg _),hCalc]

end NHBandPoisson
