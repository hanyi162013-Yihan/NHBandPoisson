module

public import NHBandPoisson.CrossoverCompactBridgePrefixGridAlignment
public import NHBandPoisson.CrossoverGaussianUnitaryBlockGridReadout
public import NHBandPoisson.CrossoverCompactBridgeExit
public import NHBandPoisson.BoundedVaryingMeanConvergence

/-! Continuous grid tests are stable when observation times are rounded
in the retained prefix instead of the full compact bridge. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

def crossoverCompactRetainedHeatGrid {G : Type*} [Group G] {L r : ℕ}
    (θ : unitInterval) (hθ : 0<(θ:ℝ)) (v : Fin (r+1)→unitInterval) (hv : ∀ i,v i≤θ)
    (x : Fin L→G) : Fin (r+1)→G :=
  let m := crossoverBlockGridIndex L 1 θ
  let hm : m≤L := by simpa only [Nat.mul_one] using mul_crossoverBlockGridIndex_le L 1 θ
  crossoverCompactFreeHeatGrid (fun i ↦ crossoverCompactPrefixGridTime θ (v i) hθ (hv i))
    (x ∘ Fin.castLE hm)

theorem measurable_crossoverCompactRetainedHeatGrid {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] {L r : ℕ} (θ : unitInterval) (hθ : 0<(θ:ℝ))
    (v : Fin (r+1)→unitInterval) (hv : ∀ i,v i≤θ) :
    Measurable (crossoverCompactRetainedHeatGrid (G:=G) (L:=L) θ hθ v hv) :=
  (measurable_crossoverCompactFreeHeatGrid _).comp
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)

private theorem ginibreGroupIntervalProduct_prefix_restrict {G : Type*} [Group G] {L m a : ℕ}
    (x : Fin L→G) (hm : m≤L) (ha : a≤m) :
    ginibreGroupIntervalProduct (x ∘ Fin.castLE hm) 0 a=ginibreGroupIntervalProduct x 0 a := by
  rw [ginibreGroupIntervalProduct_prefix _ ha,ginibreGroupIntervalProduct_prefix _ (ha.trans hm)]
  apply congrArg ginibreOrderedFinProduct
  funext i
  exact congrArg x (Fin.ext rfl)

set_option maxHeartbeats 13000000 in
theorem norm_ginibreGroupIntervalProduct_prefix_sub_le_of_one {k L a b : ℕ}
    [Nonempty (Fin k)] (x : Fin L→G[k]) (hab : a≤b) (hba : b≤a+1) (hb : b≤L)
    {e : ℝ} (he : 0<e) (hE : ∀ i,ginibreAngularStepEnergy (x i)<e^2) :
    ‖(ginibreGroupIntervalProduct x 0 b).val-(ginibreGroupIntervalProduct x 0 a).val‖<e := by
  by_cases h : a=b
  · subst b
    rwa [sub_self,norm_zero]
  have hNext : b=a+1 := by omega
  let i : Fin L := ⟨a,by omega⟩
  let u := ginibreGroupIntervalProduct x 0 a
  have hSingle : ginibreGroupIntervalProduct x a b=x i := by
    subst b
    unfold ginibreGroupIntervalProduct
    rw [dite_eq_left hb]
    have e₁ : a+1-a=1 := Nat.add_sub_cancel_left _ _
    rw [← ginibreOrderedFinProduct_cast e₁.symm (ginibreIntervalSlice x a (a+1) hb),
      ginibreOrderedFinProduct_succ,ginibreOrderedFinProduct_zero,mul_one]
    congr 1
  have hProd : ginibreGroupIntervalProduct x 0 b=u*x i := by
    rw [← ginibreGroupIntervalProduct_add_adjacent x (Nat.zero_le a) hab hb,hSingle]
  rw [hProd]
  change ‖u.val*(x i).val-u.val‖<e
  rw [show u.val*(x i).val-u.val=u.val*((x i).val-1) by rw [mul_sub,mul_one],
    CStarRing.norm_coe_unitary_mul]
  refine (l2_norm_le_sqrt_ginibreHilbertSchmidtSq _).trans_lt ?_
  have hh := Real.sqrt_lt_sqrt (ginibreAngularStepEnergy_nonneg (x i)) (hE i)
  rwa [Real.sqrt_sq he.le] at hh

set_option maxHeartbeats 23000000 in
theorem tendsto_integral_norm_crossoverCompactRetainedHeatGrid_sub_zero
    (k : ℕ) (hk : 0<k) {r : ℕ} (θ : unitInterval) (hθ : 0<(θ:ℝ))
    (v : Fin (r+1)→unitInterval) (hv : ∀ i,v i≤θ)
    (l : ℕ→ℕ) (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    {A B : ℝ} (hA : 0<A) (hAB : A≤B)
    (hCrit : ∀ᶠ n in atTop,1≤l n ∧ A≤(l n+1:ℝ)*t n ∧ (l n+1:ℝ)*t n≤B)
    (g : C(Fin (r+1)→G[k],ℂ)) :
    let μ n := ginibreSpectralHeatBridge k (t n) (l n)
    let U (n : ℕ) (x : Fin (l n+1)→G[k]) := crossoverCompactFreeHeatGrid v x
    let V (n : ℕ) (x : Fin (l n+1)→G[k]) := crossoverCompactRetainedHeatGrid θ hθ v hv x
    Tendsto (fun n ↦ ∫ x,‖g (U n x)-g (V n x)‖ ∂μ n) atTop (𝓝 0) := by
  intro μ U V
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let : MetricSpace G[k] := MetricSpace.induced (fun u : G[k] ↦ (u.val : M[k]))
    Subtype.val_injective Matrix.instL2OpNormedAddCommGroup.toMetricSpace
  let : ∀ n,IsProbabilityMeasure (μ n) :=
    fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) (l n)
  have hU (n : ℕ) : Measurable (U n) := measurable_crossoverCompactFreeHeatGrid v
  have hV (n : ℕ) : Measurable (V n) := measurable_crossoverCompactRetainedHeatGrid θ hθ v hv
  apply tendsto_integral_of_bounded_nonnegative_tails_zero μ _
    (fun n ↦ ((g.continuous.measurable.comp (hU n)).sub (g.continuous.measurable.comp (hV n))).norm) (2*‖g‖)
  · intro n x
    exact ⟨norm_nonneg _,(norm_sub_le _ _).trans
      ((add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _)).trans_eq (two_mul _).symm)⟩
  · intro ε hε
    obtain ⟨e,he,heG⟩ := g.uniform_continuity ε hε
    have hExit := tendsto_crossoverCompactBridge_exit_zero k hA hAB (sq_pos_of_pos he) l t ht₀
      (hCrit.mono fun n hn ↦ ⟨ht n,hn⟩)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hExit
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun n ↦ measure_mono ?_)
    intro x hx
    by_contra! h
    have hEnergy (i : Fin (l n+1)) : ginibreAngularStepEnergy (x i)<e^2 :=
      lt_of_not_ge fun hi ↦ h ⟨i,hi⟩
    have hD : dist (U n x) (V n x)<e := by
      apply (dist_pi_lt_iff he).mpr
      intro i
      let L := l n+1
      let m := crossoverBlockGridIndex L 1 θ
      let s := crossoverCompactPrefixGridTime θ (v i) hθ (hv i)
      let a := crossoverBlockGridIndex m 1 s
      let b := crossoverBlockGridIndex L 1 (v i)
      have hM : m≤L := by simpa only [Nat.mul_one] using mul_crossoverBlockGridIndex_le L 1 θ
      have ha : a≤m := by simpa only [Nat.mul_one] using mul_crossoverBlockGridIndex_le m 1 s
      have hb : b≤L := by simpa only [Nat.mul_one] using mul_crossoverBlockGridIndex_le L 1 (v i)
      obtain ⟨hab,hba⟩ := crossoverCompactPrefixGrid_alignment L θ (v i) hθ (hv i)
      have hEq : V n x i=ginibreGroupIntervalProduct x 0 a := by
        change ginibreGroupIntervalProduct (x ∘ Fin.castLE hM) 0 (a*1)=_
        rw [Nat.mul_one,ginibreGroupIntervalProduct_prefix_restrict x hM ha]
      have hEq' : U n x i=ginibreGroupIntervalProduct x 0 b := by
        change ginibreGroupIntervalProduct x 0 (b*1)=_
        rw [Nat.mul_one]
      rw [hEq,hEq']
      change dist (ginibreGroupIntervalProduct x 0 b).val (ginibreGroupIntervalProduct x 0 a).val<e
      rw [dist_eq_norm]
      exact norm_ginibreGroupIntervalProduct_prefix_sub_le_of_one x hab hba hb he hEnergy
    have hTest := heG hD
    rw [dist_eq_norm] at hTest
    exact (not_lt_of_ge hx) hTest

end NHBandPoisson
