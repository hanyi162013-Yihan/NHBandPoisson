module

public import NHBandPoisson.CriticalRingCircleLogPathPairGridLaw
public import NHBandPoisson.TwoBranchPositiveDyadicLaw
public import NHBandPoisson.GaussianMarkedCoordinateLimit

/-! Two disjoint growing arcs have independent Brownian limits as
entire continuous log-mass paths, also for moving starting sites. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "Segment" => C(unitInterval, ℝ)

theorem ringArcBonds_subset_of_length_le {L : ℕ} [NeZero L] (s j b : Fin L) (h : j.val ≤ b.val) :
    ringArcBonds s j ⊆ ringArcBonds s b := by
  intro i hi
  have hI := (mem_ringArcBonds_iff s j i).mp hi
  apply (mem_ringArcBonds_iff s b i).mpr
  simp only [prefixBonds,Finset.mem_filter,Finset.mem_univ,true_and] at hI ⊢
  exact hI.trans_le h

theorem card_inter_ringArcBonds_same_start {L : ℕ} [NeZero L] (s i j : Fin L) :
    (ringArcBonds s i ∩ ringArcBonds s j).card = min i.val j.val := by
  let b : Fin L := ⟨min i.val j.val,(min_le_left _ _).trans_lt i.isLt⟩
  have h : ringArcBonds s i ∩ ringArcBonds s j = ringArcBonds s b := by
    ext u
    simp only [Finset.mem_inter,mem_ringArcBonds_iff,prefixBonds,Finset.mem_filter,Finset.mem_univ,true_and]
    change ((u-s).val < i.val ∧ (u-s).val < j.val) ↔ (u-s).val < min i.val j.val
    exact lt_min_iff.symm
  rw [h,card_ringArcBonds]

set_option maxHeartbeats 12000000 in
theorem tendsto_ringWindowCircleMesoscopicLogPathProbability_near_origin
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 < A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) (b : ∀ n, Fin (k n+1)) (hb : ∀ n, 0 < (b n).val)
    (hBlock : Tendsto (fun n ↦ (b n).val) atTop atTop)
    (hRate : Tendsto (fun n ↦ ((b n).val:ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0)) 
    (i : ∀ n, Fin (k n+1)) :
    Tendsto (fun n ↦ ringWindowCircleMesoscopicLogPathProbability (W := m n+2) (k n) (left n) (U n)
      (b n) (blockCoordinate (i n):UnitAddCircle)) atTop (𝓝 criticalRingLocalBrownianLaw) := by
  have h := tendsto_ringWindowMesoscopicLogPathProbability_near_origin
    m k hk hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left b hb hBlock hRate
  refine h.congr' (hCount.mono fun n hn ↦ ?_)
  exact (ringWindowCircleMesoscopicLogPathProbability_eq_origin_at_site (m n) (k n) (hk n) (left n)
    (hU n) (fun z hz ↦ (hSub n z hz).trans (hr' n)) hn (b n) (i n) (hb n)).symm

set_option maxHeartbeats 18000000 in
theorem tendsto_ringWindowCircleDisjointMesoscopicLogPathPairProbability_near_origin
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 < A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) (b : ∀ n, Fin (k n+1)) (hb : ∀ n, 0 < (b n).val)
    (hBlock : Tendsto (fun n ↦ (b n).val) atTop atTop)
    (hRate : Tendsto (fun n ↦ ((b n).val:ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0)) 
    (i j : ∀ n, Fin (k n+1))
    (hDisjoint : ∀ᶠ n in atTop, Disjoint (ringArcBonds (i n) (b n)) (ringArcBonds (j n) (b n))) :
    Tendsto (fun n ↦ ringWindowCircleMesoscopicLogPathPairProbability (W := m n+2) (k n) (left n) (U n)
      (b n) (blockCoordinate (i n):UnitAddCircle) (blockCoordinate (j n):UnitAddCircle))
        atTop (𝓝 (criticalRingLocalBrownianLaw.prod criticalRingLocalBrownianLaw)) := by
  let B := criticalRingLocalBrownianLaw
  let P (n : ℕ) := ringWindowCircleMesoscopicLogPathPairProbability (W := m n+2) (k n) (left n) (U n)
    (b n) (blockCoordinate (i n):UnitAddCircle) (blockCoordinate (j n):UnitAddCircle)
  have hFirst : Tendsto (fun n ↦ (P n).map Prod.fst) atTop (𝓝 B) :=
    (tendsto_ringWindowCircleMesoscopicLogPathProbability_near_origin
      m k hk hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left b hb hBlock hRate i).congr
      (fun n ↦ (ringWindowCircleMesoscopicLogPathPairProbability_map_fst _ _ _ _ _ _).symm)
  have hSecond : Tendsto (fun n ↦ (P n).map Prod.snd) atTop (𝓝 B) :=
    (tendsto_ringWindowCircleMesoscopicLogPathProbability_near_origin
      m k hk hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left b hb hBlock hRate j).congr
      (fun n ↦ (ringWindowCircleMesoscopicLogPathPairProbability_map_snd _ _ _ _ _ _).symm)
  have hT := isTightMeasureSet_range_of_marginals_tendsto P hFirst hSecond
  have hC := isCompact_closure_of_isTightMeasureSet (S := range P) hT
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨R,_,φ,hφ,hR⟩ := hC.isSeqCompact (x := P ∘ ψ) (fun n ↦ subset_closure (mem_range_self _))
  let θ := ψ ∘ φ
  have hθ : Tendsto θ atTop atTop := hψ.comp hφ.tendsto_atTop
  change Tendsto (fun n ↦ P (θ n)) atTop (𝓝 R) at hR
  refine ⟨φ,?_⟩
  have hR₁ : R.map Prod.fst = B := tendsto_nhds_unique
    ((ProbabilityMeasure.continuous_map continuous_fst).continuousAt.tendsto.comp hR) (hFirst.comp hθ)
  have hR₂ : R.map Prod.snd = B := tendsto_nhds_unique
    ((ProbabilityMeasure.continuous_map continuous_snd).continuousAt.tendsto.comp hR) (hSecond.comp hθ)
  let S : Set Segment := {f | f 0 = 0}
  have hS : MeasurableSet S := measurableSet_eq_fun (continuous_eval_const (0:unitInterval)).measurable measurable_const
  have hZero {D : Segment × Segment → Segment} (hD : Measurable D) (hM : R.map D = B) :
      ∀ᵐ p ∂(R : Measure (Segment × Segment)), D p 0 = 0 := by
    apply (ae_map_iff (f := D) hD.aemeasurable hS).mp
    have h := congrArg ProbabilityMeasure.toMeasure hM
    change (R : Measure (Segment × Segment)).map D = (B : Measure Segment) at h
    rw [h]
    exact ae_criticalRingLocalBrownianLaw_at_zero
  suffices hEq : R = B.prod B by rwa [← hEq]
  apply eq_prod_of_positive_branchEuclideanEval R B hR₁ hR₂ (hZero measurable_fst hR₁) (hZero measurable_snd hR₂)
  intro d e
  let I := Fin (2^d) ⊕ Fin (2^e)
  let branch : I → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)
  let t : I → unitInterval := Sum.elim (fun i ↦ unitDyadicGrid d i.succ) (fun j ↦ unitDyadicGrid e j.succ)
  let s (n : ℕ) (a : I) := if branch a then j n else i n
  let ℓ (n : ℕ) (a : I) := mesoscopicGridSite (b n) (hb n) (t a)
  let τ (n : ℕ) (a : I) := mesoscopicGridTime (b n) (hb n) (ℓ n a) (mesoscopicGridSite_le _ _ _)
  let O := brownianBranchOverlap branch t
  have hDyadic (p : ℕ) (a : Fin (2^p)) : 0 < (unitDyadicGrid p a.succ:ℝ) := by
    rw [unitDyadicGrid_val]
    exact div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (by positivity)
  have ht (a : I) : 0 < (t a:ℝ) := by
    cases a with
    | inl i' => exact hDyadic d i'
    | inr j' => exact hDyadic e j'
  have hτ (a : I) : Tendsto (fun n ↦ τ n a) atTop (𝓝 (t a)) :=
    tendsto_mesoscopicGridTime b hb hBlock (t a)
  have hTime (a : I) : Tendsto (fun n ↦ ((ℓ n a).val:ℝ)/((b n).val:ℝ)) atTop (𝓝 (t a:ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp (hτ a)
  have hOverlap (a c : I) : Tendsto (fun n ↦
      ((ringArcBonds (s n a) (ℓ n a) ∩ ringArcBonds (s n c) (ℓ n c)).card:ℝ)/((b n).val:ℝ))
        atTop (𝓝 (O a c)) := by
    by_cases hEq : branch a = branch c
    · change Tendsto _ atTop (𝓝 (if branch a = branch c then min (t a:ℝ) (t c:ℝ) else 0))
      rw [ite_eq_left hEq]
      refine ((hTime a).min (hTime c)).congr fun n ↦ ?_
      have hs : s n c = s n a := by simp [s,hEq]
      rw [hs,card_inter_ringArcBonds_same_start,Nat.cast_min,min_div_div_right (Nat.cast_nonneg _)]
    · change Tendsto _ atTop (𝓝 (if branch a = branch c then min (t a:ℝ) (t c:ℝ) else 0))
      rw [ite_eq_right hEq]
      refine tendsto_const_nhds.congr' (hDisjoint.mono fun n hn ↦ ?_)
      have hD : Disjoint (ringArcBonds (s n a) (b n)) (ringArcBonds (s n c) (b n)) := by
        cases ha : branch a <;> cases hc : branch c <;> simp_all [s,Disjoint.symm]
      have hD' := Disjoint.mono
        (ringArcBonds_subset_of_length_le (s n a) (ℓ n a) (b n) (mesoscopicGridSite_le _ _ _))
        (ringArcBonds_subset_of_length_le (s n c) (ℓ n c) (b n) (mesoscopicGridSite_le _ _ _)) hD
      change (0:ℝ) = ((ringArcBonds (s n a) (ℓ n a) ∩ ringArcBonds (s n c) (ℓ n c)).card:ℝ)/((b n).val:ℝ)
      rw [Finset.disjoint_iff_inter_eq_empty.mp hD',Finset.card_empty,Nat.cast_zero,zero_div]
  obtain ⟨hS₀,hPhys⟩ := tendsto_ringWindowPhysicalCommonScaleArcLogMassVector_near_origin
    m k hk hWidth hA₀ hA.le hLower hUpper r hr hRadius U hU hSub hCount left
    (fun n ↦ (b n).val) hb hBlock hRate s ℓ (fun n a ↦ mesoscopicGridSite_pos _ _ _)
    (fun n a ↦ mesoscopicGridSite_le _ _ _) (fun a ↦ (t a:ℝ)) ht hTime O hOverlap
  let G (n : ℕ) := ringBranchEuclideanEval branch (τ n)
  let G₀ := ringBranchEuclideanEval branch t
  have hRead := tendsto_probabilityMeasure_map_of_varying_readout hR
    (fun n ↦ G (θ n)) (fun n ↦ (G (θ n)).continuous.measurable) G₀ G₀.continuous (by
      intro ξ hξ p q hp
      have h : Tendsto (fun n a ↦ (if branch a then (p n).2 else (p n).1) (τ (θ (ξ n)) a))
          atTop (𝓝 (fun a ↦ (if branch a then q.2 else q.1) (t a))) := by
        apply tendsto_pi_nhds.mpr
        intro a
        have hTime' := (hτ a).comp (hθ.comp hξ)
        cases branch a
        · exact continuous_eval.continuousAt.tendsto.comp
            ((continuous_fst.continuousAt.tendsto.comp hp).prodMk_nhds hTime')
        · exact continuous_eval.continuousAt.tendsto.comp
            ((continuous_snd.continuousAt.tendsto.comp hp).prodMk_nhds hTime')
      exact (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).continuousAt.tendsto.comp h)
  have hPhys' := (hPhys.comp hθ).congr' ((hθ.eventually hCount).mono fun n hn ↦
    (ringWindowCircleMesoscopicLogPathPairProbability_map_grid_eval (m (θ n)) (k (θ n)) (hk (θ n)) (left (θ n))
      (hU (θ n)) (fun z hz ↦ (hSub (θ n) z hz).trans (hr' (θ n))) hn
      (b (θ n)) (i (θ n)) (j (θ n)) (hb (θ n)) (ℓ (θ n)) (fun _ ↦ mesoscopicGridSite_le _ _ _) branch).symm)
  change R.map G₀ = (B.prod B).map G₀
  rw [show (B.prod B).map G₀ = _ from map_independentBrownianBranches_euclideanEval branch t hS₀]
  exact tendsto_nhds_unique hRead hPhys'

end NHBandPoisson
