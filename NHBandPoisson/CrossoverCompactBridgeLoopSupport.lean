module

public import NHBandPoisson.CrossoverCompactBridgePathLimit
public import NHBandPoisson.GroupedPowerCovarianceSupport

/-! The ambient path limit stays on the unitary group and is pinned
to the identity at both endpoints. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "E[" k "]" => EuclideanSpace ℂ (Fin k×Fin k)
local notation "Path[" k "]" => C(unitInterval,E[k])

private theorem ginibreGroupIntervalProduct_full {G : Type*} [Group G] {n : ℕ}
    (x : Fin n→G) : ginibreGroupIntervalProduct x 0 n=ginibreOrderedFinProduct x := by
  unfold ginibreGroupIntervalProduct
  rw [dite_eq_left (le_rfl : n≤n)]
  have he : ginibreIntervalSlice x 0 n le_rfl=x ∘ Fin.cast (Nat.sub_zero _) := by
    funext i
    apply congrArg x
    apply Fin.ext
    exact zero_add _
  rw [he,ginibreOrderedFinProduct_cast]

theorem ae_crossoverCompactBridgeInterpolatedLaw_endpoints (k l : ℕ) {τ : ℝ} (hτ : 0<τ) :
    ∀ᵐ f ∂(crossoverCompactBridgeInterpolatedLaw k l hτ:Measure Path[k]),
      f 0=crossoverCompactUnitaryEmbedding (1:G[k]) ∧
      f 1=crossoverCompactUnitaryEmbedding (1:G[k]) := by
  let e := crossoverCompactUnitaryEmbedding (1:G[k])
  let A : Set Path[k] := {f | f 0=e ∧ f 1=e}
  have hA : IsClosed A := (isClosed_eq (continuous_eval_const (0:unitInterval)) continuous_const).inter
    (isClosed_eq (continuous_eval_const (1:unitInterval)) continuous_const)
  let μ := ginibreSpectralHeatBridge k τ l
  let g := crossoverCompactBridgeInterpolatedPath (k:=k) l
  change ∀ᵐ f ∂μ.map g,f∈A
  apply (ae_map_iff (measurable_crossoverCompactBridgeInterpolatedPath l).aemeasurable hA.measurableSet).mpr
  filter_upwards [ae_ginibreSpectralHeatBridge_product_one k τ l] with x hx
  have h0 : crossoverGridEndpoint l 0=0 := by
    apply Subtype.ext
    change ((0:ℕ):ℝ)/(l+1:ℝ)=0
    simp
  have h1 : crossoverGridEndpoint l (Fin.last (l+1))=1 := by
    apply Subtype.ext
    change ((l+1:ℕ):ℝ)/(l+1:ℝ)=1
    rw [Nat.cast_add,Nat.cast_one,div_self (by positivity)]
  refine ⟨?_,?_⟩
  · change g x 0=e
    rw [← h0,crossoverCompactBridgeInterpolatedPath_at_grid]
    unfold crossoverCompactBridgeGrid
    congr 1
  · change g x 1=e
    rw [← h1,crossoverCompactBridgeInterpolatedPath_at_grid]
    unfold crossoverCompactBridgeGrid
    congr 1
    rw [Fin.val_last,ginibreGroupIntervalProduct_full,hx]

set_option maxHeartbeats 5500000 in
theorem ae_crossoverCompactBridgePathLimit_mem_unitary (k : ℕ) {T : ℝ} (hT : 0<T)
    {P : ProbabilityMeasure Path[k]} (hSched : crossoverCompactBridgeHasSchedules k hT P)
    (hEnd : ∀ᵐ f ∂(P:Measure Path[k]),
      f 0=crossoverCompactUnitaryEmbedding (1:G[k]) ∧
      f 1=crossoverCompactUnitaryEmbedding (1:G[k])) :
    ∀ᵐ f ∂(P:Measure Path[k]),∀ t,f t∈range (crossoverCompactUnitaryEmbedding (k:=k)) := by
  let K := range (crossoverCompactUnitaryEmbedding (k:=k))
  have hK : IsClosed K := (isCompact_range (continuous_crossoverCompactUnitaryEmbedding k)).isClosed
  have hEval (t : unitInterval) : ∀ᵐ f ∂(P:Measure Path[k]),f t∈K := by
    rcases eq_or_lt_of_le t.2.1 with h0|h0
    · have h : t=0 := Subtype.ext h0.symm
      subst t
      exact hEnd.mono fun f hf ↦ hf.1.symm ▸ mem_range_self (1:G[k])
    rcases eq_or_lt_of_le t.2.2 with h1|h1
    · have h : t=1 := Subtype.ext h1
      subst t
      exact hEnd.mono fun f hf ↦ hf.2.symm ▸ mem_range_self (1:G[k])
    let s : Fin 1→ℝ := fun _ ↦ (t:ℝ)
    have hs : ∀ i,0<s i := fun _ ↦ h0
    have hSum : (∑ i,s i)<1 := by simpa only [Fin.sum_univ_one] using h1
    let u := crossoverCompactScheduleTime s (fun i ↦ (hs i).le) hSum.le
    have hu : u 0=t := by
      apply Subtype.ext
      change (∑ i : Fin 1,if i ≤ (0:Fin 1) then s i else 0)=(t:ℝ)
      simp [s]
    let E (f : Path[k]) (i : Fin 1) := f (u i)
    let A : Set (Fin 1→E[k]) := (fun y ↦ y 0) ⁻¹' K
    let S := crossoverCompactBridgeScheduleLaw k 0 (fun i ↦ s i*T)
      (fun i ↦ mul_pos (hs i) hT) (mul_pos (sub_pos.mpr hSum) hT)
    let R := crossoverCompactBlockReadout k 1
    have hA : MeasurableSet A := hK.measurableSet.preimage (measurable_pi_apply _)
    have hEM : Measurable E := measurable_pi_iff.mpr fun i ↦ (continuous_eval_const (u i)).measurable
    have hRM : Measurable R := measurable_crossoverCompactBlockReadout _ _
    have hEq : (P:Measure Path[k]).map E=(S:Measure (Fin 1→G[k])).map R := by
      have h := congrArg ProbabilityMeasure.toMeasure (hSched 0 s hs hSum)
      simpa only [ProbabilityMeasure.toMeasure_map] using h
    have hAll : ∀ᵐ y ∂(S:Measure (Fin 1→G[k])).map R,y∈A :=
      (ae_map_iff hRM.aemeasurable hA).mpr (ae_of_all _ fun y ↦ mem_range_self
        (ginibreGroupIntervalProduct y 0 (0:Fin 1).val.succ))
    rw [← hEq] at hAll
    exact ((ae_map_iff hEM.aemeasurable hA).mp hAll).mono fun f hf ↦ by
      change f (u 0)∈K at hf
      rwa [hu] at hf
  have hDense : ∀ᵐ f ∂(P:Measure Path[k]),∀ m : ℕ, ∀ i : Fin (2^m+1),f (unitDyadicGrid m i)∈K :=
    ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun i ↦ hEval (unitDyadicGrid m i)
  filter_upwards [hDense] with f hf
  intro t
  exact hK.mem_of_tendsto (f.continuous.continuousAt.tendsto.comp (tendsto_unitDyadicLower t))
    (Eventually.of_forall fun m ↦ hf m (unitDyadicIndex m t))

theorem exists_crossoverCompactBridgeLoopLimit (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T) :
    ∃ P : ProbabilityMeasure Path[k], crossoverCompactBridgeHasSchedules k hT P ∧
      (∀ᵐ f ∂(P:Measure Path[k]),
        (∀ t,f t∈range (crossoverCompactUnitaryEmbedding (k:=k))) ∧
        f 0=crossoverCompactUnitaryEmbedding (1:G[k]) ∧
        f 1=crossoverCompactUnitaryEmbedding (1:G[k])) ∧
      ∀ (l : ℕ→ℕ) (τ : ℕ→ℝ) (hτ : ∀ n,0<τ n),
        Tendsto τ atTop (𝓝 0) →
        Tendsto (fun n ↦ (l n+1:ℝ)*τ n) atTop (𝓝 T) →
        Tendsto (fun n ↦ crossoverCompactBridgeInterpolatedLaw k (l n) (hτ n)) atTop (𝓝 P) := by
  obtain ⟨P,hSched,hWeak⟩ := exists_crossoverCompactBridgePathLimit k hk hT
  let τ (n : ℕ) := T/(n+1:ℝ)
  have hτ (n : ℕ) : 0<τ n := div_pos hT (by positivity)
  have hStep : Tendsto τ atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ ↦ (n+1:ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa only [τ,div_eq_mul_inv,Function.comp_apply,mul_zero] using
      (tendsto_inv_atTop_zero.comp h).const_mul T
  have hTime : Tendsto (fun n : ℕ ↦ (n+1:ℝ)*τ n) atTop (𝓝 T) := by
    refine tendsto_const_nhds.congr (fun n ↦ ?_)
    unfold τ
    field_simp
  let e := crossoverCompactUnitaryEmbedding (1:G[k])
  let A : Set Path[k] := {f | f 0=e ∧ f 1=e}
  have hA : IsClosed A := (isClosed_eq (continuous_eval_const (0:unitInterval)) continuous_const).inter
    (isClosed_eq (continuous_eval_const (1:unitInterval)) continuous_const)
  have hEnd : ∀ᵐ f ∂(P:Measure Path[k]),f∈A :=
    ae_mem_closed_of_tendsto_probabilityMeasure hA (hWeak id τ hτ hStep hTime)
      (fun n ↦ ae_crossoverCompactBridgeInterpolatedLaw_endpoints k n (hτ n))
  exact ⟨P,hSched,(ae_crossoverCompactBridgePathLimit_mem_unitary k hT hSched hEnd).and hEnd,hWeak⟩

end NHBandPoisson
