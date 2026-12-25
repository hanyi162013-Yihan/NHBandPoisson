module

public import NHBandPoisson.CrossoverSourceCompactWindingTest
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! The winding sign replacement is uniform on compact ambient path sets
near the based unitary loops and with small Hermitian step traces. -/

@[expose] public noncomputable section

open Filter Set Matrix
open scoped Topology BigOperators

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "P[" k "]" => C(unitInterval,EuclideanSpace ℂ (Fin k×Fin k))
local notation "V[" k "," l "]" => (Fin (l+1)×(Fin k×Fin k)→ℝ)

/-- Compactness upgrades a criterion on convergent subsequences to a uniform
estimate near a closed set. The observations may have different domains at each mesh. -/
private theorem compact_uniform_of_subsequences
    {M : Type*} [MetricSpace M] {V T : ℕ → Type*}
    (P : ∀ n, V n → M) (closed : ∀ n, V n → Prop)
    (steps : ∀ n, V n → T n → ℝ) (err : ∀ n, V n → ℂ)
    {S K : Set M} (hS : IsClosed S) (hne : S.Nonempty) (hK : IsCompact K)
    (seq : ∀ (g : ℕ → ℕ), Tendsto g atTop atTop → ∀ X : ∀ m, V (g m),
      (∀ m, closed (g m) (X m)) → ∀ p ∈ S,
      Tendsto (fun m ↦ P (g m) (X m)) atTop (𝓝 p) →
      (∀ r > 0, ∀ᶠ m in atTop, ∀ i, steps (g m) (X m) i ≤ r) →
      Tendsto (fun m ↦ err (g m) (X m)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ x : V n, closed n x → P n x ∈ K →
      Metric.infDist (P n x) S ≤ δ → (∀ i, steps n x i ≤ δ) → ‖err n x‖ ≤ ε := by
  by_contra h
  let δ (m : ℕ) : ℝ := 1 / (m + 1 : ℝ)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hBad (m : ℕ) : ∃ n ≥ m, ∃ x : V n, closed n x ∧ P n x ∈ K ∧
      Metric.infDist (P n x) S ≤ δ m ∧ (∀ i, steps n x i ≤ δ m) ∧ ε < ‖err n x‖ := by
    have hp : 0 < δ m := by dsimp [δ]; positivity
    have hn := fun H ↦ h (Exists.intro (δ m) (And.intro hp H))
    obtain ⟨n, hnm, hfail⟩ := frequently_atTop.mp (not_eventually.mp hn) m
    push Not at hfail
    exact ⟨n, hnm, hfail⟩
  choose n hn X hClosed hKX hNear hStep hDiff using hBad
  obtain ⟨p, _, φ, hφ, hY⟩ := hK.isSeqCompact hKX
  have hNearLim := squeeze_zero (fun m ↦ Metric.infDist_nonneg (x := P (n m) (X m)) (s := S))
    hNear hδ
  have hInf : Metric.infDist p S = 0 := tendsto_nhds_unique
    (((Metric.continuous_infDist_pt S).tendsto p).comp hY) (hNearLim.comp hφ.tendsto_atTop)
  have hg : Tendsto (n ∘ φ) atTop atTop :=
    (tendsto_atTop_mono hn tendsto_id).comp hφ.tendsto_atTop
  have hT := seq (n ∘ φ) hg (fun m ↦ X (φ m)) (fun m ↦ hClosed (φ m)) p
    ((hS.mem_iff_infDist_zero hne).mpr hInf) hY (by
      intro r hr
      filter_upwards [(hδ.comp hφ.tendsto_atTop).eventually_le_const hr] with m hm i
      exact (hStep (φ m) i).trans hm)
  have hSmall := hT.norm.eventually_le_const (show ‖(0 : ℂ)‖ < ε by simpa using hε)
  obtain ⟨m, hm⟩ := hSmall.exists
  exact (hDiff (φ m)).not_ge hm

set_option maxHeartbeats 12500000 in
theorem exists_eventually_crossoverSourceCompactFlatPhase_approx_windingSignTest_on_compact
    {k : ℕ} (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (a : ℕ→ℂ)
    (hG : ∀ᶠ n in atTop,IsUnit (ginibreFlatAugmentedSiteEdge (l n+1) (a n)).det)
    (K : Set P[k]) (hK : IsCompact K) {ε : ℝ} (hε : 0<ε) :
    let P (n : ℕ) (X : V[k,l n]) := crossoverCompactBridgeInterpolatedPath (l n)
      (crossoverCompactDecodedChartIncrements X)
    let S := crossoverSourceCompactBasedLoopSet k
    let f := crossoverSourceCompactWindingSignTest k k
    ∃ δ>0,∀ᶠ n in atTop,∀ X : V[k,l n],
      ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements X)=1 →
      P n X∈K → Metric.infDist (P n X) S≤δ →
      (∀ i, |(ginibreCyclicCoordinateMatrix X i).trace.re|≤δ) →
      ‖Complex.exp (ginibreFlatAngularTraceCoefficient (l n) k (a n)*(-Complex.I)*
        ∑ i,((ginibreCyclicCoordinateMatrix X i).trace.re:ℂ))-f (P n X)‖≤ε := by
  intro P S f
  let T (n : ℕ) (X : V[k,l n]) :=
    Complex.exp (ginibreFlatAngularTraceCoefficient (l n) k (a n)*(-Complex.I)*
      ∑ i,((ginibreCyclicCoordinateMatrix X i).trace.re:ℂ))-f (P n X)
  have hS : S.Nonempty := by
    let u := crossoverCompactUnitaryEmbedding (1:G[k])
    exact ⟨ContinuousMap.const _ u, fun _ ↦ mem_range_self _, rfl, rfl⟩
  apply compact_uniform_of_subsequences P
    (fun n X ↦ ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements X)=1)
    (fun n X i ↦ |(ginibreCyclicCoordinateMatrix X i).trace.re|) T
    (isClosed_crossoverSourceCompactBasedLoop k) hS hK _ hε
  intro g hg X hClosed p hp hPath hTrace
  exact tendsto_exp_crossoverSourceCompactDecodedFlatPhase_sub_windingSignTest
    (l ∘ g) (hl.comp hg) (a ∘ g) (hg.eventually hG) X hClosed ⟨p,hp⟩ hPath hTrace

end NHBandPoisson
