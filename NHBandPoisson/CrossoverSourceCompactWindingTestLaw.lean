module

public import NHBandPoisson.CrossoverSourceCompactWindingTestUniform
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The exact linear phase can be replaced in probability by the winding
sign test under compact weak limits supported on based unitary loops. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

local notation "P[" k "]" => C(unitInterval,EuclideanSpace ℂ (Fin k×Fin k))
local notation "V[" k "," l "]" => (Fin (l+1)×(Fin k×Fin k)→ℝ)

set_option maxHeartbeats 12500000 in
theorem tendsto_measureReal_crossoverSourceCompactFlatPhase_sub_windingSignTest_gt
    {k : ℕ} (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (a : ℕ→ℂ)
    (hG : ∀ᶠ n in atTop,IsUnit (ginibreFlatAugmentedSiteEdge (l n+1) (a n)).det)
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (μ : ∀ n,ProbabilityMeasure (Ω n))
    (X : ∀ n,Ω n→V[k,l n]) (hX : ∀ n,Measurable (X n))
    (A : ∀ n,Set (Ω n))
    (hClosed : ∀ n x, x∈A n → ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (X n x))=1)
    {Q : ProbabilityMeasure P[k]}
    (hSupport : ∀ᵐ p ∂(Q:Measure P[k]),p∈crossoverSourceCompactBasedLoopSet k) :
    let Y n (x : Ω n) := crossoverCompactBridgeInterpolatedPath (l n)
      (crossoverCompactDecodedChartIncrements (X n x))
    Tendsto (fun n ↦ (μ n).map (Y n)) atTop (𝓝 Q) →
    (∀ ρ>0,Tendsto (fun n ↦ (μ n:Measure (Ω n)).real
      {x | x∈A n ∧ ∃ i,ρ < |(ginibreCyclicCoordinateMatrix (X n x) i).trace.re|}) atTop (𝓝 0)) →
    ∀ ε>0,Tendsto (fun n ↦ (μ n:Measure (Ω n)).real {x | x∈A n ∧ ε <
      ‖Complex.exp (ginibreFlatAngularTraceCoefficient (l n) k (a n)*(-Complex.I)*
        ∑ i,((ginibreCyclicCoordinateMatrix (X n x) i).trace.re:ℂ))-
        crossoverSourceCompactWindingSignTest k k (Y n x)‖}) atTop (𝓝 0) := by
  intro Y hY hTrace ε hε
  let ν n := (μ n).map (Y n)
  let S := crossoverSourceCompactBasedLoopSet k
  let T (n : ℕ) (x : Ω n) :=
    Complex.exp (ginibreFlatAngularTraceCoefficient (l n) k (a n)*(-Complex.I)*
      ∑ i,((ginibreCyclicCoordinateMatrix (X n x) i).trace.re:ℂ))-
      crossoverSourceCompactWindingSignTest k k (Y n x)
  have hYMeas (n : ℕ) : Measurable (Y n) :=
    (measurable_crossoverCompactBridgeInterpolatedPath _).comp
      (measurable_crossoverCompactDecodedChartIncrements.comp (hX n))
  let U := insert Q (range ν)
  have hTight := isTightMeasureSet_of_isCompact_closure hY.isCompact_insert_range.closure
  rw [Metric.tendsto_nhds]
  intro η hη
  let e : ℝ := η/4
  have he : 0<e := by dsimp [e]; positivity
  obtain ⟨K,hK,hKBound⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight
    (ENNReal.ofReal e) (ENNReal.ofReal_pos.mpr he)
  obtain ⟨ρ,hρ,hGood⟩ := exists_eventually_crossoverSourceCompactFlatPhase_approx_windingSignTest_on_compact
    l hl a hG K hK hε
  let F : Set P[k] := {p | ρ≤Metric.infDist p S}
  have hF : IsClosed F := isClosed_le continuous_const (Metric.continuous_infDist_pt S)
  have hF₀ : (Q:Measure P[k]) F=0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    exact hSupport.mono fun p hp h ↦ by
      change ρ≤Metric.infDist p S at h
      rw [Metric.infDist_zero_of_mem hp] at h
      exact hρ.not_ge h
  have hFsmall : ∀ᶠ n in atTop,(ν n:Measure P[k]) F<ENNReal.ofReal e := by
    have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hY hF
    rw [hF₀] at h
    exact eventually_lt_of_limsup_lt (h.trans_lt (ENNReal.ofReal_pos.mpr he))
  filter_upwards [hGood,hFsmall,(hTrace ρ hρ).eventually_le_const he] with n hn hFn hRn
  let Kc := (Y n) ⁻¹' Kᶜ
  let Fp := (Y n) ⁻¹' F
  let Rp : Set (Ω n) := {x | x∈A n ∧ ∃ i,ρ < |(ginibreCyclicCoordinateMatrix (X n x) i).trace.re|}
  have hν : (ν n:Measure P[k])∈{((p : ProbabilityMeasure P[k]):Measure P[k]) | p∈U} :=
    ⟨ν n,mem_insert_of_mem _ (mem_range_self n),rfl⟩
  have hKc : (μ n:Measure (Ω n)).real Kc≤e := by
    apply ENNReal.toReal_le_of_le_ofReal he.le
    have h := hKBound _ hν
    change ((μ n:Measure (Ω n)).map (Y n)) Kᶜ≤_ at h
    rwa [Measure.map_apply (hYMeas n) hK.isClosed.measurableSet.compl] at h
  have hFp : (μ n:Measure (Ω n)).real Fp≤e := by
    apply ENNReal.toReal_le_of_le_ofReal he.le
    change ((μ n:Measure (Ω n)).map (Y n)) F<ENNReal.ofReal e at hFn
    rw [Measure.map_apply (hYMeas n) hF.measurableSet] at hFn
    exact hFn.le
  have hSub : {x : Ω n | x∈A n ∧ ε < ‖T n x‖}⊆Kc ∪ (Fp ∪ Rp) := by
    intro x hx
    by_contra h
    have hxK : Y n x∈K := by
      by_contra hKx
      exact h (Or.inl hKx)
    have hxF : Metric.infDist (Y n x) S≤ρ :=
      le_of_not_ge fun hFx ↦ h (Or.inr (Or.inl hFx))
    have hxR (i : Fin (l n+1)) : |(ginibreCyclicCoordinateMatrix (X n x) i).trace.re|≤ρ :=
      le_of_not_gt fun hi ↦ h (Or.inr (Or.inr ⟨hx.1,i,hi⟩))
    exact (not_lt_of_ge (hn (X n x) (hClosed n x hx.1) hxK hxF hxR)) hx.2
  change dist ((μ n:Measure (Ω n)).real {x | x∈A n ∧ ε < ‖T n x‖}) 0<η
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  refine ((measureReal_mono hSub).trans ((measureReal_union_le _ _).trans
    (add_le_add hKc ((measureReal_union_le _ _).trans (add_le_add hFp hRn))))).trans_lt ?_
  dsimp only [e]
  linarith only [hη]

end NHBandPoisson
