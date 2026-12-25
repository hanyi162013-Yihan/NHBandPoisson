module

public import NHBandPoisson.CrossoverCompactBridgeGridInterpolationError
public import NHBandPoisson.MarkedCompactCharacteristicProduct
public import NHBandPoisson.CrossoverCompactGaugeConvergence

/-! A characteristic factorization on the lattice grid transfers to
joint weak convergence of the mark and the interpolated grid. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "E[" k "]" => EuclideanSpace ℂ (Fin k×Fin k)
local notation "Path[" k "]" => C(unitInterval,E[k])

theorem continuous_crossoverCompactPathEval {k r : ℕ} (v : Fin (r+1)→unitInterval) :
    Continuous (fun f : Path[k] ↦ fun i ↦ f (v i)) :=
  continuous_pi fun i ↦ continuous_eval_const (v i)

set_option maxHeartbeats 5500000 in
theorem tendsto_crossoverCompactBridge_markedGrid_of_charCovariance (k : ℕ)
    {r : ℕ} (v : Fin (r+1)→unitInterval) (l : ℕ→ℕ) (t : ℕ→ℝ)
    (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0)) {T : ℝ} (hT : 0<T)
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : ∀ᶠ n in atTop,1≤l n)
    (a : ∀ n,(Fin (l n+1)→G[k])→ℝ) (ha : ∀ n,Measurable (a n))
    (A : ProbabilityMeasure ℝ) (B : ProbabilityMeasure Path[k]) :
    let μ n : ProbabilityMeasure (Fin (l n+1)→G[k]) :=
      ⟨ginibreSpectralHeatBridge k (t n) (l n),isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _⟩
    let p n := crossoverCompactBridgeInterpolatedPath (k:=k) (l n)
    let U n (x : Fin (l n+1)→G[k]) := crossoverCompactFreeHeatGrid v x
    let Eval (f : Path[k]) (i : Fin (r+1)) := f (v i)
    Tendsto (fun n ↦ (μ n).map (a n)) atTop (𝓝 A) →
    Tendsto (fun n ↦ (μ n).map (p n)) atTop (𝓝 B) →
    (∀ (ξ : ℝ) (g : C(Fin (r+1)→G[k],ℂ)),
      let c n (x : Fin (l n+1)→G[k]) := Complex.exp (Complex.I*(↑(ξ*a n x):ℂ))
      Tendsto (fun n ↦ (∫ x,c n x*g (U n x) ∂(μ n:Measure _))-
        (∫ x,c n x ∂(μ n:Measure _))*(∫ x,g (U n x) ∂(μ n:Measure _))) atTop (𝓝 0)) →
    Tendsto (fun n ↦ (μ n).map (fun x ↦ (a n x,Eval (p n x)))) atTop (𝓝 (A.prod (B.map Eval))) := by
  intro μ p U Eval hA hB hCov
  let e (u : Fin (r+1)→G[k]) (i : Fin (r+1)) := crossoverCompactUnitaryEmbedding (u i)
  have he : Continuous e := continuous_pi fun i ↦
    (continuous_crossoverCompactUnitaryEmbedding k).comp (continuous_apply i)
  have hU (n : ℕ) : Measurable (U n) := measurable_crossoverCompactFreeHeatGrid v
  have hE : Continuous Eval := continuous_crossoverCompactPathEval v
  let Y n := Eval ∘ p n
  let Z n := e ∘ U n
  have hp (n : ℕ) : Measurable (p n) := measurable_crossoverCompactBridgeInterpolatedPath _
  have hY (n : ℕ) : Measurable (Y n) := hE.measurable.comp (hp n)
  have hZ (n : ℕ) : Measurable (Z n) := he.measurable.comp (hU n)
  have hDist (ε : ℝ) (hε : 0<ε) :
      Tendsto (fun n ↦ (μ n:Measure _) {x | ε<dist (Y n x) (Z n x)}) atTop (𝓝 0) :=
    tendsto_measure_crossoverCompactBridgeInterpolatedGrid_diff k v l t ht ht₀ hT hTime hl hε
  have hYlim : Tendsto (fun n ↦ (μ n).map (Y n)) atTop (𝓝 (B.map Eval)) := by
    refine ((ProbabilityMeasure.continuous_map hE).continuousAt.tendsto.comp hB).congr fun n ↦ ?_
    exact ProbabilityMeasure.toMeasure_injective (Measure.map_map hE.measurable (hp n))
  have hZlim : Tendsto (fun n ↦ (μ n).map (Z n)) atTop (𝓝 (B.map Eval)) := by
    apply tendsto_probabilityMeasure_map_of_coupled_dist_zero μ Z Y hZ hY _ hYlim
    intro ε hε
    simp_rw [dist_comm (Z _ _) (Y _ _)]
    exact hDist ε hε
  have hJ := tendsto_probabilityMeasure_markedEmbedded_of_charCovariance e he μ a U ha hU A
    (B.map Eval) hA hZlim hCov
  apply tendsto_probabilityMeasure_map_of_coupled_dist_zero μ
    (fun n x ↦ (a n x,Y n x)) (fun n x ↦ (a n x,Z n x))
    (fun n ↦ (ha n).prodMk (hY n)) (fun n ↦ (ha n).prodMk (hZ n)) ?_ hJ
  intro ε hε
  refine (hDist ε hε).congr fun n ↦ ?_
  congr 1
  ext x
  change (ε<dist (Y n x) (Z n x))↔ε<dist (a n x,Y n x) (a n x,Z n x)
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]

end NHBandPoisson
