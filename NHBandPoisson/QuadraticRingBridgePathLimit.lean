module

public import NHBandPoisson.QuadraticRingInterpolatedMarginals
public import NHBandPoisson.UnitDyadicPathLaw
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Functional Brownian bridge convergence for the Gaussian quadratic
reference model of the ring log-mass process. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

def HasQuadraticRingBridgeMarginals (q : ℝ) (Q : ProbabilityMeasure C(unitInterval, ℝ)) : Prop :=
  ∀ (k : ℕ) (t : Fin (k+1) → unitInterval),
    Q.map (fun f i ↦ f (t i)) =
      (zeroMeanMultivariateGaussianLaw
        (Matrix.of fun i j ↦ unitIntervalBridgeCovarianceKernel (t i:ℝ) (t j:ℝ)/(2*(1-q)/3))).map
          (fun x : EuclideanSpace ℝ (Fin (k+1)) ↦ x.ofLp)

theorem quadraticRingBridgeMarginals_unique {q : ℝ} {P Q : ProbabilityMeasure C(unitInterval, ℝ)}
    (hP : HasQuadraticRingBridgeMarginals q P) (hQ : HasQuadraticRingBridgeMarginals q Q) : P = Q := by
  apply probabilityMeasure_eq_of_unitDyadicPathEval
  intro m
  exact (hP (2^m) (unitDyadicGrid m)).trans (hQ (2^m) (unitDyadicGrid m)).symm

set_option maxHeartbeats 4200000 in
theorem exists_tendsto_quadraticRingInterpolatedPathLaw {q δ : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ)
    (L : ℕ → ℕ) (hL₀ : ∀ n, 0 < L n) (hL : Tendsto L atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) :
    ∃ Q : ProbabilityMeasure C(unitInterval, ℝ),
      Tendsto (fun n ↦ quadraticRingInterpolatedPathLaw q (W n) (L n)) atTop (𝓝 Q) ∧
        HasQuadraticRingBridgeMarginals q Q := by
  let P (n : ℕ) := quadraticRingInterpolatedPathLaw q (W n) (L n)
  let S := range P
  have hT : IsTightMeasureSet {((μ : ProbabilityMeasure C(unitInterval, ℝ)) : Measure C(unitInterval, ℝ)) |
      μ ∈ S} := by
    convert isTightMeasureSet_quadraticRingInterpolatedPathLaw hq hδ hδ' hBulk L hL₀ W hW using 1
    ext M
    constructor
    · rintro ⟨μ,⟨n,rfl⟩,rfl⟩
      exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨P n,mem_range_self n,rfl⟩
  have hC : IsCompact (closure S) := isCompact_closure_of_isTightMeasureSet hT
  have he : ∀ᶠ n in (atTop : Filter ℕ), P n ∈ closure S :=
    Eventually.of_forall fun n ↦ subset_closure (mem_range_self n)
  obtain ⟨Q,_,hQ⟩ := hC.exists_mapClusterPt (le_principal_iff.mpr (mem_map.mpr he))
  have hM {R : ProbabilityMeasure C(unitInterval, ℝ)} (hR : MapClusterPt R atTop P) :
      HasQuadraticRingBridgeMarginals q R := by
    intro k t
    obtain ⟨ψ,hψ,hRψ⟩ := hR.tendsto_subseq
    have hC : Continuous (fun (f : C(unitInterval, ℝ)) (i : Fin (k+1)) ↦ f (t i)) :=
      continuous_pi fun i ↦ continuous_eval_const (t i)
    have h₁ := (ProbabilityMeasure.continuous_map hC).continuousAt.tendsto.comp hRψ
    have h₂ := (tendsto_quadraticRingInterpolatedPathLaw_eval hq hδ hδ' hBulk
      L hL₀ hL W hW t).comp hψ.tendsto_atTop
    exact tendsto_nhds_unique h₁ h₂
  exact ⟨Q,hC.tendsto_nhds_of_unique_mapClusterPt he
    (fun R _ hR ↦ quadraticRingBridgeMarginals_unique (hM hR) (hM hQ)),hM hQ⟩

set_option maxHeartbeats 2400000 in
theorem exists_quadraticRingBrownianBridgePathLaw {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    ∃ Q : ProbabilityMeasure C(unitInterval, ℝ), HasQuadraticRingBridgeMarginals q Q := by
  have hNat : Tendsto (fun n : ℕ ↦ n+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    exact hn.trans (Nat.le_succ n)
  obtain ⟨Q,_,hQ⟩ := exists_tendsto_quadraticRingInterpolatedPathLaw (δ:=1-q)
    hq (sub_pos.mpr hq') (sub_le_self _ hq) (by linarith) (fun n ↦ n+1) (fun _ ↦ by omega)
    hNat (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
  exact ⟨Q,hQ⟩

/-- The Brownian bridge law with variance rate 3/(2(1-q)). -/
def quadraticRingBrownianBridgePathLaw (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1) :
    ProbabilityMeasure C(unitInterval, ℝ) :=
  Classical.choose (exists_quadraticRingBrownianBridgePathLaw hq hq')

theorem quadraticRingBrownianBridgePathLaw_marginals (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1) :
    HasQuadraticRingBridgeMarginals q (quadraticRingBrownianBridgePathLaw q hq hq') :=
  Classical.choose_spec (exists_quadraticRingBrownianBridgePathLaw hq hq')

theorem tendsto_quadraticRingInterpolatedPathLaw_bridge {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (L : ℕ → ℕ) (hL₀ : ∀ n, 0 < L n) (hL : Tendsto L atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) :
    Tendsto (fun n ↦ quadraticRingInterpolatedPathLaw q (W n) (L n)) atTop
      (𝓝 (quadraticRingBrownianBridgePathLaw q hq hq')) := by
  obtain ⟨Q,hQ,hM⟩ := exists_tendsto_quadraticRingInterpolatedPathLaw (δ:=1-q)
    hq (sub_pos.mpr hq') (sub_le_self _ hq) (by linarith) L hL₀ hL W hW
  rwa [quadraticRingBridgeMarginals_unique hM (quadraticRingBrownianBridgePathLaw_marginals q hq hq')] at hQ

end NHBandPoisson
