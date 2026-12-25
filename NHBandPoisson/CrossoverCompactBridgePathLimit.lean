module

public import NHBandPoisson.CrossoverCompactBridgeTightness
public import NHBandPoisson.CrossoverCompactOrderedSchedule
public import NHBandPoisson.UnitPathInteriorEvalLaw

/-! The compact spectral bridge converges as a continuous path at
positive total time. Its law is characterized by its exact heat
kernel finite-dimensional distributions. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "E[" k "]" => EuclideanSpace ℂ (Fin k×Fin k)
local notation "Path[" k "]" => C(unitInterval,E[k])

def crossoverCompactBridgeHasSchedules (k : ℕ) {T : ℝ} (hT : 0<T)
    (P : ProbabilityMeasure Path[k]) : Prop :=
  ∀ (m : ℕ) (s : Fin (m+1)→ℝ) (hs : ∀ i,0<s i) (hsum : (∑ i,s i)<1),
    let t := crossoverCompactScheduleTime s (fun i ↦ (hs i).le) hsum.le
    let S := crossoverCompactBridgeScheduleLaw k m (fun i ↦ s i*T)
      (fun i ↦ mul_pos (hs i) hT) (mul_pos (sub_pos.mpr hsum) hT)
    P.map (fun f : Path[k] ↦ fun i ↦ f (t i))=S.map (crossoverCompactBlockReadout k (m+1))

theorem eq_of_crossoverCompactBridgeHasSchedules (k : ℕ) {T : ℝ} (hT : 0<T)
    {P Q : ProbabilityMeasure Path[k]} (hP : crossoverCompactBridgeHasSchedules k hT P)
    (hQ : crossoverCompactBridgeHasSchedules k hT Q) : P=Q := by
  apply probabilityMeasure_eq_of_ordered_interior_path_eval
  intro m t hMono hFirst hLast
  obtain ⟨s,hs,hsum,he⟩ := exists_crossoverCompactScheduleTime_eq t hMono hFirst hLast
  rw [← he]
  exact (hP m s hs hsum).trans (hQ m s hs hsum).symm

private theorem isCompact_closure_crossoverCompactBridgeInterpolatedLaw (k : ℕ) (hk : 0<k)
    {T : ℝ} (hT : 0<T) (l : ℕ→ℕ) (τ : ℕ→ℝ) (hτ : ∀ n,0<τ n)
    (hStep : Tendsto τ atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*τ n) atTop (𝓝 T)) :
    IsCompact (closure (range fun n ↦ crossoverCompactBridgeInterpolatedLaw k (l n) (hτ n))) := by
  let P (n : ℕ) := crossoverCompactBridgeInterpolatedLaw k (l n) (hτ n)
  apply isCompact_closure_of_isTightMeasureSet (S:=range P)
  have hRange : {((μ : ProbabilityMeasure Path[k]) : Measure Path[k]) | μ ∈ range P} =
      range (fun n ↦ (P n : Measure Path[k])) := by
    ext V
    constructor
    · rintro ⟨_,⟨n,rfl⟩,rfl⟩
      exact mem_range_self n
    · rintro ⟨n,rfl⟩
      exact ⟨P n,mem_range_self n,rfl⟩
  rw [hRange]
  have hLower : T/2<T := by linarith only [hT]
  have hUpper : T<2*T := by linarith only [hT]
  have hbounds : ∀ᶠ n in atTop,T/2≤(l n+1:ℝ)*τ n ∧ (l n+1:ℝ)*τ n≤2*T := by
    filter_upwards [hTime.eventually (lt_mem_nhds hLower),hTime.eventually (gt_mem_nhds hUpper)]
      with n hn h'n
    exact ⟨hn.le,h'n.le⟩
  exact isTightMeasureSet_crossoverCompactBridgeInterpolatedLaw k hk
    (half_pos hT) (hLower.le.trans hUpper.le) l τ hτ hStep hbounds

set_option maxHeartbeats 6700000 in
theorem exists_crossoverCompactBridgePathLimit (k : ℕ) (hk : 0<k)
    {T : ℝ} (hT : 0<T) :
    ∃ P : ProbabilityMeasure Path[k], crossoverCompactBridgeHasSchedules k hT P ∧
      ∀ (l : ℕ→ℕ) (τ : ℕ→ℝ) (hτ : ∀ n,0<τ n),
        Tendsto τ atTop (𝓝 0) →
        Tendsto (fun n ↦ (l n+1:ℝ)*τ n) atTop (𝓝 T) →
        Tendsto (fun n ↦ crossoverCompactBridgeInterpolatedLaw k (l n) (hτ n)) atTop (𝓝 P) := by
  let u (n : ℕ) := T/(n+1:ℝ)
  have hu (n : ℕ) : 0<u n := div_pos hT (by positivity)
  have hU : Tendsto u atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ ↦ (n+1:ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa only [u,div_eq_mul_inv,Function.comp_apply,mul_zero] using
      (tendsto_inv_atTop_zero.comp h).const_mul T
  have hTime : Tendsto (fun n : ℕ ↦ (n+1:ℝ)*u n) atTop (𝓝 T) := by
    refine tendsto_const_nhds.congr (fun n ↦ ?_)
    unfold u
    field_simp
  let P₀ (n : ℕ) := crossoverCompactBridgeInterpolatedLaw k n (hu n)
  obtain ⟨P,_,ψ,hψ,hP⟩ := (isCompact_closure_crossoverCompactBridgeInterpolatedLaw
    k hk hT id u hu hU hTime).isSeqCompact (x:=P₀) (fun n ↦ subset_closure (mem_range_self n))
  have hPFin : crossoverCompactBridgeHasSchedules k hT P := by
    intro m s hs hsum
    exact crossoverCompactBridgePathLimit_map_schedule k m s hs hsum ψ (u∘ψ)
      (fun n ↦ hu (ψ n)) hT (hU.comp hψ.tendsto_atTop) (hTime.comp hψ.tendsto_atTop) hP
  refine ⟨P,hPFin,?_⟩
  intro l τ hτ hStep hT'
  have hC := isCompact_closure_crossoverCompactBridgeInterpolatedLaw k hk hT l τ hτ hStep hT'
  let Q₀ (n : ℕ) := crossoverCompactBridgeInterpolatedLaw k (l n) (hτ n)
  apply tendsto_of_subseq_tendsto
  intro α hα
  obtain ⟨Q,_,β,hβ,hQ⟩ := hC.isSeqCompact (x:=Q₀∘α)
    (fun n ↦ subset_closure (mem_range_self (α n)))
  let γ := α∘β
  have hγ : Tendsto γ atTop atTop := hα.comp hβ.tendsto_atTop
  have hQFin : crossoverCompactBridgeHasSchedules k hT Q := by
    intro m s hs hsum
    exact crossoverCompactBridgePathLimit_map_schedule k m s hs hsum (l∘γ) (τ∘γ)
      (fun n ↦ hτ (γ n)) hT (hStep.comp hγ) (hT'.comp hγ) hQ
  have he : Q=P := eq_of_crossoverCompactBridgeHasSchedules k hT hQFin hPFin
  exact ⟨β,he ▸ hQ⟩

end NHBandPoisson
