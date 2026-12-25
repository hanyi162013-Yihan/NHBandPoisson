module

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! On a countable space, convergence of all probability masses to a
probability law gives uniform convergence over events. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace NHBandPoisson

theorem tendstoUniformly_discreteProbability_of_singletons
    {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    (P : ℕ→Measure X) [∀ n,IsProbabilityMeasure (P n)] (Q : Measure X) [IsProbabilityMeasure Q]
    (h : ∀ x,Tendsto (fun n ↦ (P n).real {x}) atTop (𝓝 (Q.real {x}))) :
    TendstoUniformly (fun n S ↦ (P n).real S) (fun S ↦ Q.real S) atTop := by
  classical
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  let τ := ε/4
  have hτ : 0<τ := by unfold τ; positivity
  let r := ENNReal.ofReal (1-τ)
  have hr : r<1 := by
    unfold r
    rw [← ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)]
    linarith
  have hTotal : (∑' x : X,Q {x})=1 := by
    simpa only [Set.indicator_univ,measure_univ] using
      Q.tsum_indicator_apply_singleton univ MeasurableSet.univ
  rw [ENNReal.tsum_eq_iSup_sum] at hTotal
  obtain ⟨K,hK⟩ := lt_iSup_iff.mp (hTotal ▸ hr)
  rw [sum_measure_singleton] at hK
  have hKMeas : MeasurableSet (K : Set X) := K.finite_toSet.measurableSet
  have hKReal : r.toReal<Q.real K :=
    (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top Q _)).mpr hK
  have hrLower : 1-τ≤r.toReal := by
    by_cases h₀ : 0≤1-τ
    · exact le_of_eq (ENNReal.toReal_ofReal h₀).symm
    · exact (lt_of_not_ge h₀).le.trans ENNReal.toReal_nonneg
  have hQTail : Q.real (K:Set X)ᶜ<τ := by
    rw [probReal_compl_eq_one_sub hKMeas]
    linarith
  let M (n : ℕ) := ∑ x∈K,|(P n).real {x}-Q.real {x}|
  have hM : Tendsto M atTop (𝓝 0) := by
    have he (x : X) : Tendsto (fun n ↦ |(P n).real {x}-Q.real {x}|) atTop (𝓝 0) := by
      have hc : Tendsto (fun _ : ℕ ↦ Q.real {x}) atTop (𝓝 (Q.real {x})) := tendsto_const_nhds
      simpa only [sub_self,abs_zero] using ((h x).sub hc).abs
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum K (fun x _ ↦ he x)
  have hNear : ∀ᶠ n in atTop,M n<τ := hM.eventually (isOpen_Iio.mem_nhds hτ)
  have hPart (n : ℕ) (S : Set X) : |(P n).real (S∩K)-Q.real (S∩K)|≤M n := by
    let J := K.filter fun x ↦ x∈S
    have hJ : (J:Set X)=S∩(K:Set X) := by
      ext x
      simp [J,and_comm]
    rw [← hJ,← sum_measureReal_singleton (μ:=P n) J,← sum_measureReal_singleton (μ:=Q) J,
      ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ ↦ abs_nonneg _))
  filter_upwards [hNear] with n hn S
  have hKDiff : |(P n).real K-Q.real K|≤M n := by simpa only [univ_inter] using hPart n univ
  have hPTail : (P n).real (K:Set X)ᶜ<τ+M n := by
    rw [probReal_compl_eq_one_sub hKMeas]
    rw [probReal_compl_eq_one_sub hKMeas] at hQTail
    have hbd := (abs_le.mp hKDiff).1
    linarith
  have hPS := measureReal_inter_add_sdiff (μ:=P n) (s:=S) hKMeas
  have hQS := measureReal_inter_add_sdiff (μ:=Q) (s:=S) hKMeas
  have hPRem : (P n).real (S\(K:Set X))≤(P n).real (K:Set X)ᶜ :=
    measureReal_mono (fun _ hx ↦ hx.2)
  have hQRem : Q.real (S\(K:Set X))≤Q.real (K:Set X)ᶜ :=
    measureReal_mono (fun _ hx ↦ hx.2)
  have hPN : 0≤(P n).real (S\(K:Set X)) := measureReal_nonneg
  have hQN : 0≤Q.real (S\(K:Set X)) := measureReal_nonneg
  have hDiff := abs_le.mp (hPart n S)
  rw [Real.dist_eq,abs_lt]
  dsimp only [τ] at *
  exact ⟨by linarith [hDiff.1],by linarith [hDiff.2]⟩

end NHBandPoisson
