module

public import NHBandPoisson.CrossoverCompactBridgeScheduleLimit
public import NHBandPoisson.CrossoverCompactBridgeScheduleMesh
public import NHBandPoisson.ObservationTotalVariationLimit
public import NHBandPoisson.ProbabilityMeasureMapFamily

/-! Every weak limit of the interpolated bridges has the finite
dimensional distributions given by the compact heat kernels. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "E[" k "]" => EuclideanSpace ℂ (Fin k×Fin k)
local notation "Path[" k "]" => C(unitInterval,E[k])

def crossoverCompactScheduleTime {m : ℕ} (s : Fin m→ℝ)
    (hs : ∀ i,0≤s i) (hsum : (∑ i,s i)≤1) (i : Fin m) : unitInterval :=
  ⟨∑ j, if j ≤ i then s j else 0,by
    refine ⟨Finset.sum_nonneg (fun j _ ↦ by split_ifs <;> simp [hs]),?_⟩
    exact (Finset.sum_le_sum (fun j _ ↦ by split_ifs <;> simp [hs])).trans hsum⟩

def crossoverCompactBlockReadout (k m : ℕ) (y : Fin m→G[k]) (i : Fin m) : E[k] :=
  crossoverCompactUnitaryEmbedding (ginibreGroupIntervalProduct y 0 (i.val+1))

theorem measurable_crossoverCompactBlockReadout (k m : ℕ) :
    Measurable (crossoverCompactBlockReadout k m) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (continuous_crossoverCompactUnitaryEmbedding k).measurable.comp
    (measurable_ginibreGroupIntervalProduct m 0 (i.val+1))

def crossoverCompactBridgeScheduleLaw (k m : ℕ) (s : Fin (m+1)→ℝ) {r : ℝ}
    (hs : ∀ i,0<s i) (hr : 0<r) : ProbabilityMeasure (Fin (m+1)→G[k]) :=
  ⟨(Measure.pi (fun _ : Fin (m+1) ↦ complexUnitaryHaar (Fin k))).withDensity
      (crossoverCompactBridgeScheduleDensity k s r),
    ⟨by
      rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
      exact lintegral_crossoverCompactBridgeScheduleDensity k m s hs hr⟩⟩

theorem continuous_crossoverCompactSchedulePathEval (k m : ℕ) :
    Continuous (fun p : (Fin m→unitInterval)×Path[k] ↦ fun i ↦ p.2 (p.1 i)) := by
  apply continuous_pi
  intro i
  exact continuous_eval.comp (continuous_snd.prodMk ((continuous_apply i).comp continuous_fst))

private theorem crossoverCompactBlockOffset_eq_sum {m : ℕ} (d : Fin m→ℕ) (i : Fin m) :
    crossoverCompactBlockOffset d (i.val+1)=∑ j, if j ≤ i then d j else 0 := by
  unfold crossoverCompactBlockOffset
  have hset : (Finset.range m).filter (fun j ↦ j ≤ i.val)=Finset.range (i.val+1) := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  have e : (∑ j : Fin m, if j ≤ i then d j else 0)=
      ∑ j ∈ Finset.range m, if j ≤ i.val then (if h : j<m then d ⟨j,h⟩ else 0) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro a _
    simp only [dite_eq_left a.isLt]
    rfl
  rw [e,← Finset.sum_filter,hset]

set_option maxHeartbeats 8300000 in
theorem crossoverCompactBridgePathLimit_map_schedule (k m : ℕ) (s : Fin (m+1)→ℝ)
    (hs : ∀ i,0<s i) (hsum : (∑ i,s i)<1)
    (l : ℕ→ℕ) (τ : ℕ→ℝ) (hτ : ∀ n,0<τ n)
    {T : ℝ} (hT : 0<T) (hStep : Tendsto τ atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*τ n) atTop (𝓝 T))
    {P : ProbabilityMeasure Path[k]}
    (hP : Tendsto (fun n ↦ crossoverCompactBridgeInterpolatedLaw k (l n) (hτ n)) atTop (𝓝 P)) :
    let t := crossoverCompactScheduleTime s (fun i ↦ (hs i).le) hsum.le
    let S := crossoverCompactBridgeScheduleLaw k m (fun i ↦ s i*T)
      (fun i ↦ mul_pos (hs i) hT) (mul_pos (sub_pos.mpr hsum) hT)
    P.map (fun f : Path[k] ↦ fun i ↦ f (t i))=S.map (crossoverCompactBlockReadout k (m+1)) := by
  intro t S
  obtain ⟨d,r,hd,hLength,hFrac,hDur,hRest⟩ := exists_crossoverCompactBridgeScheduleMesh (m+1) s hs
    hsum l τ hτ hT hStep hTime
  let D (n : ℕ) := ∑ i,d n i
  let L (n : ℕ) := D n+r n
  let P' (n : ℕ) := crossoverCompactBridgeInterpolatedLaw k (L n) (hτ n)
  have hP' : Tendsto P' atTop (𝓝 P) := hP.congr' (hLength.mono fun n hn ↦ by simp only [P',L,D,hn])
  let a (n : ℕ) (i : Fin (m+1)) : Fin (L n+2) :=
    ⟨crossoverCompactBlockOffset (d n) (i.val+1),
      (crossoverCompactBlockOffset_le (d n) (Nat.succ_le_of_lt i.isLt)).trans_lt (by unfold L D; omega)⟩
  let u (n : ℕ) (i : Fin (m+1)) := crossoverGridEndpoint (L n) (a n i)
  let F (v : Fin (m+1)→unitInterval) (p : Path[k]) (i : Fin (m+1)) := p (v i)
  have hu : Tendsto u atTop (𝓝 t) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun n ↦ (crossoverCompactBlockOffset (d n) (i.val+1):ℝ)/(L n+1)) atTop
      (𝓝 (∑ j,if j ≤ i then s j else 0))
    have hSummand (j : Fin (m+1)) : Tendsto (fun n ↦ if j ≤ i then (d n j:ℝ)/(l n+1) else 0)
        atTop (𝓝 (if j ≤ i then s j else 0)) := by
      split_ifs
      · exact tendsto_pi_nhds.mp hFrac j
      · exact tendsto_const_nhds
    refine (tendsto_finsetSum Finset.univ fun j _ ↦ hSummand j).congr' ?_
    filter_upwards [hLength] with n hn
    change (∑ j,if j ≤ i then (d n j:ℝ)/(l n+1) else 0)=_
    rw [show L n=l n from hn,crossoverCompactBlockOffset_eq_sum,Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  have hE := (continuous_probabilityMeasure_map_family
      (continuous_crossoverCompactSchedulePathEval k (m+1))).continuousAt.tendsto.comp
    (hu.prodMk_nhds hP')
  let Q (n : ℕ) := crossoverCompactBridgeScheduleLaw k m (fun i ↦ (d n i:ℝ)*τ n)
    (fun i ↦ mul_pos (Nat.cast_pos.mpr (hd n i)) (hτ n)) (show 0<(r n+1:ℝ)*τ n from mul_pos (by positivity) (hτ n))
  let f := crossoverCompactBlockReadout k (m+1)
  have hf := measurable_crossoverCompactBlockReadout k (m+1)
  have hTV := tendsto_tvDist_crossoverCompactBridgeSchedule k m
    (fun n i ↦ (d n i:ℝ)*τ n) (fun n ↦ (r n+1:ℝ)*τ n) (fun i ↦ s i*T)
    (fun n i ↦ mul_pos (Nat.cast_pos.mpr (hd n i)) (hτ n))
    (fun n ↦ mul_pos (by positivity) (hτ n)) (fun i ↦ mul_pos (hs i) hT) (mul_pos (sub_pos.mpr hsum) hT) hDur hRest
  have hRead : Tendsto (fun n ↦ (Q n).map f) atTop (𝓝 (S.map f)) :=
    tendsto_probabilityMeasure_map_of_tvDist_tendsto_zero Q (fun _ ↦ S) (fun _ ↦ f) (fun _ ↦ hf)
      hTV tendsto_const_nhds
  have hKnot (n : ℕ) : (P' n).map (F (u n))=(Q n).map f := by
    let μ := ginibreSpectralHeatBridge k (τ n) (L n)
    let I := crossoverCompactBridgeInterpolatedPath (k:=k) (L n)
    let V (x : Fin (L n+1)→G[k]) :=
      crossoverCompactHeatBlockProducts (d n) (fun j ↦ x (Fin.castSucc (Fin.castAdd (r n) j)))
    have hF : Measurable (F (u n)) := measurable_pi_iff.mpr fun i ↦ (continuous_eval_const _).measurable
    have hV := map_crossover_compactBridge_blockProducts k (m+1) (r n) (d n) (hd n) (hτ n)
    apply ProbabilityMeasure.toMeasure_injective
    change (μ.map I).map (F (u n)) = ((Q n):Measure (Fin (m+1)→G[k])).map f
    change μ.map V = (Q n:Measure (Fin (m+1)→G[k])) at hV
    rw [← hV,Measure.map_map hF (measurable_crossoverCompactBridgeInterpolatedPath _)]
    have hVM : Measurable V := (measurable_crossoverCompactHeatBlockProducts (d n)).comp
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)
    rw [Measure.map_map hf hVM]
    congr 1
    funext x i
    change I x (crossoverGridEndpoint (L n) (a n i))=f (V x) i
    rw [crossoverCompactBridgeInterpolatedPath_at_grid]
    apply congrArg crossoverCompactUnitaryEmbedding
    exact ginibreGroupIntervalProduct_crossoverCompactBlockPrefix (d n)
      (show D n≤L n+1 by unfold L; omega) x i.succ
  exact tendsto_nhds_unique hE (hRead.congr fun n ↦ (hKnot n).symm)

end NHBandPoisson
