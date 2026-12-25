module

public import NHBandPoisson.CrossoverSourceCompactTraceWindingSign
public import Mathlib.Analysis.Complex.Tietze

/-! The winding sign has a bounded continuous extension to the ambient
compact path space, suitable for testing the reference weak limits. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology BoundedContinuousFunction

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "P[" k "]" => C(unitInterval,EuclideanSpace ℂ (Fin k×Fin k))
local notation "V[" k "," l "]" => (Fin (l+1)×(Fin k×Fin k)→ℝ)
def crossoverSourceCompactBasedLoopSet (k : ℕ) : Set P[k] :=
  {p | (∀ t,p t∈range (crossoverCompactUnitaryEmbedding (k:=k))) ∧
    p 0=crossoverCompactUnitaryEmbedding (1:G[k]) ∧ p 1=crossoverCompactUnitaryEmbedding (1:G[k])}

theorem isClosed_crossoverSourceCompactBasedLoop (k : ℕ) : IsClosed (crossoverSourceCompactBasedLoopSet k) := by
  let U := range (crossoverCompactUnitaryEmbedding (k:=k))
  have hU : IsClosed U := (isCompact_range (continuous_crossoverCompactUnitaryEmbedding k)).isClosed
  have hOn : IsClosed {p : P[k] | ∀ t,p t∈U} := by
    rw [show {p : P[k] | ∀ t,p t∈U}=⋂ t : unitInterval,{p : P[k] | p t∈U} by ext p; simp]
    exact isClosed_iInter fun t ↦ hU.preimage (continuous_eval_const t)
  have h₀ : IsClosed {p : P[k] | p 0=crossoverCompactUnitaryEmbedding (1:G[k])} :=
    isClosed_eq (continuous_eval_const 0) continuous_const
  have h₁ : IsClosed {p : P[k] | p 1=crossoverCompactUnitaryEmbedding (1:G[k])} :=
    isClosed_eq (continuous_eval_const 1) continuous_const
  exact hOn.inter (h₀.inter h₁)

theorem exists_crossoverSourceCompactWindingSignTest (k j : ℕ) :
    ∃ f : P[k]→ᵇℂ,‖f‖≤1 ∧ ∀ p : CrossoverSourceCompactBasedLoop k,
      f p.val=(-1:ℂ)^((j:ℤ)*crossoverSourceCompactDeterminantWinding p) := by
  let e : CrossoverSourceCompactBasedLoop k→ᵇℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ (continuous_crossoverSourceCompactDeterminantWindingSign k j) 1
      (fun p ↦ by rw [norm_zpow,norm_neg,norm_one,one_zpow])
  have he : ‖e‖≤1 := (e.norm_le zero_le_one).mpr fun p ↦ by
    change ‖(-1:ℂ)^((j:ℤ)*crossoverSourceCompactDeterminantWinding p)‖≤1
    rw [norm_zpow,norm_neg,norm_one,one_zpow]
  obtain ⟨f,hf,hEq⟩ := BoundedContinuousFunction.exists_norm_eq_domRestrict_eq
    (isClosed_crossoverSourceCompactBasedLoop k) ℂ e
  refine ⟨f,hf.le.trans he,?_⟩
  intro p
  exact congrArg (fun v : CrossoverSourceCompactBasedLoop k→ᵇℂ ↦ v p) hEq

def crossoverSourceCompactWindingSignTest (k j : ℕ) : P[k]→ᵇℂ :=
  (exists_crossoverSourceCompactWindingSignTest k j).choose

theorem norm_crossoverSourceCompactWindingSignTest_le (k j : ℕ) :
    ‖crossoverSourceCompactWindingSignTest k j‖≤1 :=
  (exists_crossoverSourceCompactWindingSignTest k j).choose_spec.1

theorem crossoverSourceCompactWindingSignTest_apply {k : ℕ} (j : ℕ) (p : CrossoverSourceCompactBasedLoop k) :
    crossoverSourceCompactWindingSignTest k j p.val=(-1:ℂ)^((j:ℤ)*crossoverSourceCompactDeterminantWinding p) :=
  (exists_crossoverSourceCompactWindingSignTest k j).choose_spec.2 p

theorem tendsto_exp_crossoverSourceCompactDecodedFlatPhase_sub_windingSignTest {k : ℕ}
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (a : ℕ→ℂ) (hG : ∀ᶠ n in atTop,IsUnit (ginibreFlatAugmentedSiteEdge (l n+1) (a n)).det)
    (X : ∀ n,V[k,l n]) (hClosed : ∀ n,ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (X n))=1)
    (p : CrossoverSourceCompactBasedLoop k)
    (hPath : Tendsto (fun n ↦ crossoverCompactBridgeInterpolatedPath (l n)
      (crossoverCompactDecodedChartIncrements (X n))) atTop (𝓝 p.val))
    (hTrace : ∀ ε>0,∀ᶠ n in atTop,∀ i, |(ginibreCyclicCoordinateMatrix (X n) i).trace.re|≤ε) :
    Tendsto (fun n ↦ Complex.exp (ginibreFlatAngularTraceCoefficient (l n) k (a n)*(-Complex.I)*
      ∑ i,((ginibreCyclicCoordinateMatrix (X n) i).trace.re:ℂ)) -
      crossoverSourceCompactWindingSignTest k k (crossoverCompactBridgeInterpolatedPath (l n)
        (crossoverCompactDecodedChartIncrements (X n)))) atTop (𝓝 0) := by
  let f := crossoverSourceCompactWindingSignTest k k
  have hF : Tendsto (fun n ↦ f (crossoverCompactBridgeInterpolatedPath (l n)
      (crossoverCompactDecodedChartIncrements (X n)))) atTop (𝓝 (f p.val)) :=
    (f.continuous.tendsto p.val).comp hPath
  have hc : Tendsto (fun _ : ℕ ↦ f p.val) atTop (𝓝 (f p.val)) := tendsto_const_nhds
  have h := hc.sub hF
  change Tendsto (fun n ↦ f p.val-f (crossoverCompactBridgeInterpolatedPath (l n)
    (crossoverCompactDecodedChartIncrements (X n)))) atTop (𝓝 (f p.val-f p.val)) at h
  rw [sub_self] at h
  apply h.congr'
  filter_upwards [eventually_exp_crossoverSourceCompactDecodedFlatPhase_eq_determinantWindingSign
    l hl a hG X hClosed p hPath hTrace] with n hn
  rw [hn,show f p.val=_ from crossoverSourceCompactWindingSignTest_apply k p]

end NHBandPoisson
