module

public import NHBandPoisson.CrossoverConeBridgePrefixConditioningTV
public import NHBandPoisson.CrossoverConeFreePathPrefixMarkov
public import NHBandPoisson.MeasureTotalVariationMapProduct

/-! Restriction to an earlier prefix decreases total variation, so
return-window pinning is uniform over all prefixes bounded away from time one. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Elementwise ProbabilityTheory Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "Q[" k "]" => C(unitInterval,M[k])

theorem tvDist_crossoverConeAffinePrefix_mono {k : ℕ} {u v : unitInterval}
    (hv : 0<v) (huv : u≤v) (μ ν : Measure Q[k]) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist (μ.map (crossoverConeAffinePrefix k u)) (ν.map (crossoverConeAffinePrefix k u)) ≤
      tvDist (μ.map (crossoverConeAffinePrefix k v)) (ν.map (crossoverConeAffinePrefix k v)) := by
  have hv' : 0<(v:ℝ) := hv
  let a : unitInterval := ⟨(u:ℝ)/(v:ℝ),div_nonneg u.property.1 hv'.le,(div_le_one hv').mpr huv⟩
  have ha : (v:ℝ)*(a:ℝ)=u := by
    change (v:ℝ)*((u:ℝ)/(v:ℝ))=u
    rw [mul_comm,div_mul_cancel₀ _ hv'.ne']
  let f := crossoverConeAffinePrefix k a
  let g := crossoverConeAffinePrefix k v
  let h := crossoverConeAffinePrefix k u
  have hf : Measurable f := (continuous_crossoverConeAffinePrefix k a).measurable
  have hg : Measurable g := (continuous_crossoverConeAffinePrefix k v).measurable
  have hEq : f ∘ g = h := funext (crossoverConeAffinePrefix_comp ha)
  have hMap (ρ : Measure Q[k]) : (ρ.map g).map f = ρ.map h := by
    rw [Measure.map_map hf hg,hEq]
  change tvDist (μ.map h) (ν.map h) ≤ tvDist (μ.map g) (ν.map g)
  rw [← hMap μ,← hMap ν]
  exact tvDist_map_le_of_measurable (μ.map g) (ν.map g) hf

theorem tendsto_tvDist_crossoverFreeWeylConePathLaw_condition_returnBall_movingPrefix
    {T : ℝ} (hT : 0<T) (k : ℕ) (v : unitInterval) (hv₀ : 0<v) (hv₁ : v<1)
    (u : ℕ → unitInterval) (hu : ∀ n, u n ≤ v)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (hr₀ : ∀ n, 0<r n) :
    let hE (n : ℕ) := measure_crossoverFreeWeylConePathLaw_returnBallEvent_ne_zero hT k (hr₀ n)
    Tendsto (fun n ↦
      let e := crossoverConeAffinePrefix (k+1) (u n)
      tvDist ((crossoverConditionalProbability (crossoverFreeWeylConePathLaw hT k)
        (crossoverConeReturnBallEvent k (r n)) (hE n) : Measure Q[k+1]).map e)
        ((crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map e)) atTop (𝓝 0) := by
  intro hE
  let ρ (n : ℕ) := (crossoverConditionalProbability (crossoverFreeWeylConePathLaw hT k)
    (crossoverConeReturnBallEvent k (r n)) (hE n) : Measure Q[k+1])
  let μ := (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1])
  change Tendsto (fun n ↦ tvDist ((ρ n).map (crossoverConeAffinePrefix (k+1) (u n)))
    (μ.map (crossoverConeAffinePrefix (k+1) (u n)))) atTop (𝓝 0)
  exact squeeze_zero (fun _ ↦ tvDist_nonneg)
    (fun n ↦ tvDist_crossoverConeAffinePrefix_mono hv₀ (hu n) (ρ n) μ)
    (tendsto_tvDist_crossoverFreeWeylConePathLaw_condition_returnBall_prefix hT k v hv₀ hv₁ r hr hr₀)

end NHBandPoisson
