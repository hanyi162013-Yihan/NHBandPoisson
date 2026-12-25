module

public import NHBandPoisson.FiniteSwitchWalkCrossing
public import NHBandPoisson.PoissonSwitchBridgeEndpoint

/-! Reflection of the Gaussian grid increments controls the
probability of a Brownian level crossing on each dyadic grid. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

def dyadicPathAbove (m : ℕ) (a : ℝ) : Set C(unitInterval, ℝ) :=
  {f | ∃ i : Fin (2^m+1), a < f (unitDyadicGrid m i)}

def pathEndpointAbove (a : ℝ) : Set C(unitInterval, ℝ) :=
  {f | a < f 1}

def pathEndpointAtMost (b : ℝ) : Set C(unitInterval, ℝ) :=
  {f | f 1 ≤ b}

theorem measurableSet_pathEndpointAtMost (b : ℝ) : MeasurableSet (pathEndpointAtMost b) :=
  measurableSet_le (ContinuousMap.measurable_eval _) measurable_const

def dyadicPathLargeIncrement (m : ℕ) (δ : ℝ) : Set C(unitInterval, ℝ) :=
  {f | ∃ i : Fin (2^m), δ < |f (unitDyadicGrid m i.succ)-f (unitDyadicGrid m i.castSucc)|}

theorem measurableSet_dyadicPathAbove (m : ℕ) (a : ℝ) : MeasurableSet (dyadicPathAbove m a) := by
  have he : dyadicPathAbove m a = ⋃ i : Fin (2^m+1), {f | a < f (unitDyadicGrid m i)} := by
    ext f
    simp [dyadicPathAbove]
  rw [he]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const (ContinuousMap.measurable_eval _)

theorem measurableSet_pathEndpointAbove (a : ℝ) : MeasurableSet (pathEndpointAbove a) :=
  measurableSet_lt measurable_const (ContinuousMap.measurable_eval _)

theorem measurableSet_dyadicPathLargeIncrement (m : ℕ) (δ : ℝ) :
    MeasurableSet (dyadicPathLargeIncrement m δ) := by
  have he : dyadicPathLargeIncrement m δ = ⋃ i : Fin (2^m),
      {f | δ < |f (unitDyadicGrid m i.succ)-f (unitDyadicGrid m i.castSucc)|} := by
    ext f
    simp [dyadicPathLargeIncrement]
  rw [he]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)))

theorem map_poissonSwitchBrownianPathLaw_unitDyadicGrid (m : ℕ) :
    (poissonSwitchBrownianPathLaw:Measure C(unitInterval, ℝ)).map (unitDyadicPathEval m) =
      (Measure.pi fun i : Fin (2^m) ↦ gaussianReal 0
        ((((unitDyadicGrid m i.succ:ℝ)-(unitDyadicGrid m i.castSucc:ℝ))*poissonSwitchVarianceRate).toNNReal)).map
        (switchIncrementPrefixSum (k:=2^m)) := by
  let t := unitDyadicGrid m
  let s (i : Fin (2^m+1)) := (t i:ℝ)
  have hS : Monotone s := fun _ _ h ↦ monotone_unitDyadicGrid m h
  have h₀ : s 0 = 0 := by unfold s t; rw [unitDyadicGrid_zero]; rfl
  change ((poissonSwitchBrownianPathLaw.map (poissonInterpolatedSwitchPathEval t)) :
    Measure (Fin (2^m+1) → ℝ)) = _
  rw [poissonSwitchBrownianPathLaw_eval t (monotone_unitDyadicGrid m) (unitDyadicGrid_zero m),
    ← poissonCumulativeSwitchGaussianLimitLaw_eq_Brownian s hS h₀]
  rfl

set_option maxHeartbeats 8000000 in
theorem poissonSwitchBrownianPathLaw_grid_endpoint_crossing_estimates (m : ℕ) {a b δ : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ a) (hδ : 0 ≤ δ) :
    let Q := (poissonSwitchBrownianPathLaw:Measure C(unitInterval, ℝ))
    Q.real (dyadicPathAbove m a ∩ pathEndpointAtMost b) ≤ Q.real (pathEndpointAbove (2*a-b)) ∧
      Q.real (pathEndpointAbove (2*a-b+2*δ)) ≤
        Q.real (dyadicPathAbove m a ∩ pathEndpointAtMost b)+Q.real (dyadicPathLargeIncrement m δ) := by
  intro Q
  let n := 2^m
  let t := unitDyadicGrid m
  let ν (i : Fin n) :=
    gaussianReal 0 ((((t i.succ:ℝ)-(t i.castSucc:ℝ))*poissonSwitchVarianceRate).toNNReal)
  have (i : Fin n) : IsProbabilityMeasure (ν i) := by unfold ν; infer_instance
  let P := Measure.pi ν
  let e := unitDyadicPathEval m
  let s := switchIncrementPrefixSum (k:=n)
  have he : Measurable e := (continuous_unitDyadicPathEval m).measurable
  have hs : Measurable s := (continuous_switchIncrementPrefixSum n).measurable
  have hMap : Q.map e = P.map s := map_poissonSwitchBrownianPathLaw_unitDyadicGrid m
  have hApply (B : Set (Fin (n+1) → ℝ)) (hB : MeasurableSet B) :
      Q.real (e ⁻¹' B) = P.real (s ⁻¹' B) := by
    unfold Measure.real
    rw [← Measure.map_apply he hB,← Measure.map_apply hs hB,hMap]
  have hEval (i : Fin (n+1)) : Measurable (fun x : Fin (n+1) → ℝ ↦ x i) := measurable_pi_apply i
  have hE : Q.real (dyadicPathAbove m a ∩ pathEndpointAtMost b) =
      P.real {x | (∃ j : Fin (n+1), a < s x j) ∧ s x (Fin.last n) ≤ b} := by
    let C : Set (Fin (n+1) → ℝ) := {f | ∃ i, a < f i}
    let D : Set (Fin (n+1) → ℝ) := {f | f (Fin.last n) ≤ b}
    have hC : MeasurableSet C := by
      have he' : C = ⋃ i : Fin (n+1), {f | a < f i} := by ext x; simp [C]
      rw [he']
      exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const (hEval i)
    have hD : MeasurableSet D := measurableSet_le (hEval _) measurable_const
    have hEq : e ⁻¹' (C ∩ D) = dyadicPathAbove m a ∩ pathEndpointAtMost b := by
      ext f
      change ((∃ i : Fin (n+1), a < f (t i)) ∧ f (t (Fin.last n)) ≤ b) ↔
        ((∃ i : Fin (n+1), a < f (t i)) ∧ f 1 ≤ b)
      rw [show t (Fin.last n) = 1 from unitDyadicGrid_last m]
    rw [← hEq]
    exact hApply _ (hC.inter hD)
  have hT (b : ℝ) : Q.real (pathEndpointAbove b) = P.real {x | b < s x (Fin.last n)} := by
    let B : Set (Fin (n+1) → ℝ) := {f | b < f (Fin.last n)}
    have hB : MeasurableSet B := measurableSet_lt measurable_const (hEval _)
    have hEq : e ⁻¹' B = pathEndpointAbove b := by
      ext f
      change b < f (unitDyadicGrid m (Fin.last (2^m))) ↔ b < f 1
      rw [unitDyadicGrid_last]
    rw [← hEq]
    exact hApply B hB
  have hU : Q.real (dyadicPathLargeIncrement m δ) = P.real {x | ∃ i : Fin n, δ < |x i|} := by
    let B : Set (Fin (n+1) → ℝ) := {f | ∃ i : Fin n, δ < |f i.succ-f i.castSucc|}
    have hB : MeasurableSet B := by
      have he' : B = ⋃ i : Fin n, {f | δ < |f i.succ-f i.castSucc|} := by ext x; simp [B]
      rw [he']
      exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((hEval i.succ).sub (hEval i.castSucc)))
    have hEq : s ⁻¹' B = {x | ∃ i : Fin n, δ < |x i|} := by
      ext x
      change (∃ i : Fin n, δ < |s x i.succ-s x i.castSucc|) ↔ ∃ i : Fin n, δ < |x i|
      simp only [s,switchIncrementPrefixSum_succ,add_sub_cancel_left]
    exact (hApply B hB).trans (congrArg P.real hEq)
  rw [hE,hT,hT,hU]
  exact switchWalk_endpoint_crossing_estimates ν (fun i ↦ by unfold ν; rw [gaussianReal_map_neg,neg_zero]) ha hb hδ

theorem poissonSwitchBrownianPathLaw_grid_crossing_estimates (m : ℕ) {a δ : ℝ}
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) :
    let Q := (poissonSwitchBrownianPathLaw:Measure C(unitInterval, ℝ))
    Q.real (dyadicPathAbove m a) ≤ 2*Q.real (pathEndpointAbove a) ∧
      Q.real (pathEndpointAbove a)+Q.real (pathEndpointAbove (a+2*δ)) ≤
        Q.real (dyadicPathAbove m a)+Q.real (dyadicPathLargeIncrement m δ) := by
  intro Q
  let E := dyadicPathAbove m a
  let T := pathEndpointAbove a
  let B := E ∩ pathEndpointAtMost a
  have hT : T ⊆ E := fun f hf ↦ ⟨Fin.last _,by rw [unitDyadicGrid_last]; exact hf⟩
  have hU : T ∪ B = E := by
    apply Subset.antisymm (union_subset hT inter_subset_left)
    intro f hf
    rcases le_or_gt (f 1) a with h | h
    · exact Or.inr ⟨hf,h⟩
    · exact Or.inl h
  have hd : Disjoint T B :=
    disjoint_left.mpr fun f hf hb ↦ (show a < f 1 from hf).not_ge hb.2
  have hEq : Q.real E = Q.real T+Q.real B := by
    rw [← hU,measureReal_union hd ((measurableSet_dyadicPathAbove m a).inter (measurableSet_pathEndpointAtMost a))]
  have h := poissonSwitchBrownianPathLaw_grid_endpoint_crossing_estimates m ha (b:=a) le_rfl hδ
  rw [show 2*a-a = a by ring] at h
  change Q.real B ≤ Q.real T ∧ Q.real (pathEndpointAbove (a+2*δ)) ≤ Q.real B+Q.real (dyadicPathLargeIncrement m δ) at h
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

end NHBandPoisson.PlanarPoissonSample
