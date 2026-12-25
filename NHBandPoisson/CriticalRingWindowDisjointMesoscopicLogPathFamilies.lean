module

public import NHBandPoisson.CriticalRingWindowDisjointMesoscopicLogPaths
public import NHBandPoisson.CriticalRingCircleLogPathFamilyGridLaw
public import NHBandPoisson.FinitePathFamilyDyadicLaw

/-! Every fixed finite family of pairwise disjoint growing arcs
converges jointly to independent Brownian paths. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "Segment" => C(unitInterval, ℝ)

theorem tendsto_ringArcBondOverlap_of_disjoint_family
    {I J : Type*} [DecidableEq J] (L : ℕ → ℕ) [∀ n, NeZero (L n)]
    (b : ∀ n, Fin (L n))
    (i : ∀ n, J → Fin (L n))
    (hDisjoint : ∀ᶠ n in atTop, Pairwise (fun a c ↦ Disjoint (ringArcBonds (i n a) (b n))
      (ringArcBonds (i n c) (b n))))
    (branch : I → J) (t : I → unitInterval)
    (ℓ : ∀ n, I → Fin (L n)) (hℓ : ∀ n a, (ℓ n a).val ≤ (b n).val)
    (hTime : ∀ a, Tendsto (fun n ↦ ((ℓ n a).val:ℝ)/((b n).val:ℝ)) atTop (𝓝 (t a:ℝ)))
    (a c : I) :
    Tendsto (fun n ↦ ((ringArcBonds (i n (branch a)) (ℓ n a) ∩
      ringArcBonds (i n (branch c)) (ℓ n c)).card:ℝ)/((b n).val:ℝ))
      atTop (𝓝 (brownianFamilyOverlap branch t a c)) := by
  let s (n : ℕ) (a : I) := i n (branch a)
  change Tendsto _ atTop (𝓝 (if branch a = branch c then min (t a:ℝ) (t c:ℝ) else 0))
  by_cases hEq : branch a = branch c
  · rw [ite_eq_left hEq]
    refine ((hTime a).min (hTime c)).congr fun n ↦ ?_
    have hs : i n (branch c) = i n (branch a) := congrArg (i n) hEq.symm
    rw [hs,card_inter_ringArcBonds_same_start,Nat.cast_min,min_div_div_right (Nat.cast_nonneg _)]
  · rw [ite_eq_right hEq]
    refine tendsto_const_nhds.congr' (hDisjoint.mono fun n hn ↦ ?_)
    have hD : Disjoint (ringArcBonds (s n a) (b n)) (ringArcBonds (s n c) (b n)) := hn hEq
    have hD' := Disjoint.mono
      (ringArcBonds_subset_of_length_le (s n a) (ℓ n a) (b n) (hℓ n a))
      (ringArcBonds_subset_of_length_le (s n c) (ℓ n c) (b n) (hℓ n c)) hD
    change (0:ℝ) = ((ringArcBonds (s n a) (ℓ n a) ∩ ringArcBonds (s n c) (ℓ n c)).card:ℝ)/((b n).val:ℝ)
    rw [Finset.disjoint_iff_inter_eq_empty.mp hD',Finset.card_empty,Nat.cast_zero,zero_div]

set_option maxHeartbeats 18000000 in
theorem tendsto_ringWindowCircleDisjointMesoscopicLogPathFamilyProbability_near_origin
    {J : Type*} [Fintype J] [DecidableEq J]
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
    (i : ∀ n, J → Fin (k n+1))
    (hDisjoint : ∀ᶠ n in atTop, Pairwise (fun a c ↦ Disjoint (ringArcBonds (i n a) (b n))
      (ringArcBonds (i n c) (b n)))) :
    Tendsto (fun n ↦ ringWindowCircleMesoscopicLogPathFamilyProbability (W := m n+2) (k n) (left n) (U n)
      (b n) (fun j ↦ (blockCoordinate (i n j):UnitAddCircle)))
      atTop (𝓝 (criticalRingLocalBrownianFamilyLaw J)) := by
  let B := criticalRingLocalBrownianLaw
  let S := criticalRingLocalBrownianFamilyLaw J
  let P (n : ℕ) := ringWindowCircleMesoscopicLogPathFamilyProbability (W := m n+2) (k n) (left n) (U n)
    (b n) (fun j ↦ (blockCoordinate (i n j):UnitAddCircle))
  have hMarg (j : J) : Tendsto (fun n ↦ (P n).map (Function.eval j)) atTop (𝓝 B) :=
    (tendsto_ringWindowCircleMesoscopicLogPathProbability_near_origin
      m k hk hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left b hb hBlock hRate
        (fun n ↦ i n j)).congr
      (fun n ↦ (ringWindowCircleMesoscopicLogPathFamilyProbability_map_eval _ _ _ _ _ j).symm)
  have hT := isTightMeasureSet_range_of_finite_marginals_tendsto P (fun _ ↦ B) hMarg
  have hC := isCompact_closure_of_isTightMeasureSet (S := range P) hT
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨R,_,φ,hφ,hR⟩ := hC.isSeqCompact (x := P ∘ ψ) (fun n ↦ subset_closure (mem_range_self _))
  let θ := ψ ∘ φ
  have hθ : Tendsto θ atTop atTop := hψ.comp hφ.tendsto_atTop
  change Tendsto (fun n ↦ P (θ n)) atTop (𝓝 R) at hR
  refine ⟨φ,?_⟩
  have hR₁ (j : J) : R.map (Function.eval j) = B := tendsto_nhds_unique
    ((ProbabilityMeasure.continuous_map (continuous_apply j)).continuousAt.tendsto.comp hR) ((hMarg j).comp hθ)
  have hZ₁ : ∀ᵐ p ∂(R : Measure (J → Segment)), ∀ j, p j 0 = 0 :=
    ae_all_iff.mpr fun j ↦ ae_path_zero_of_map_eq_brownian R (Function.eval j) (measurable_pi_apply j) (hR₁ j)
  have hZ₂ : ∀ᵐ p ∂(S : Measure (J → Segment)), ∀ j, p j 0 = 0 :=
    ae_all_iff.mpr fun j ↦ ae_path_zero_of_map_eq_brownian S (Function.eval j) (measurable_pi_apply j)
      (criticalRingLocalBrownianFamilyLaw_map_eval j)
  suffices hEq : R = S by
    change Tendsto (fun n ↦ P (θ n)) atTop (𝓝 S)
    rwa [← hEq]
  apply eq_of_positive_dyadic_family_evals R S hZ₁ hZ₂
  intro d t G₀
  let I := J × Fin (2^d)
  let branch : I → J := Prod.fst
  let s (n : ℕ) (a : I) := i n (branch a)
  let ℓ (n : ℕ) (a : I) := mesoscopicGridSite (b n) (hb n) (t a)
  let τ (n : ℕ) (a : I) := mesoscopicGridTime (b n) (hb n) (ℓ n a) (mesoscopicGridSite_le _ _ _)
  let O := brownianFamilyOverlap branch t
  have ht (a : I) : 0 < (t a:ℝ) := by
    change 0 < (unitDyadicGrid d a.2.succ:ℝ)
    rw [unitDyadicGrid_val]
    exact div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (by positivity)
  have hτ (a : I) : Tendsto (fun n ↦ τ n a) atTop (𝓝 (t a)) :=
    tendsto_mesoscopicGridTime b hb hBlock (t a)
  have hTime (a : I) : Tendsto (fun n ↦ ((ℓ n a).val:ℝ)/((b n).val:ℝ)) atTop (𝓝 (t a:ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp (hτ a)
  have hOverlap := tendsto_ringArcBondOverlap_of_disjoint_family (fun n ↦ k n+1) b i hDisjoint
    branch t ℓ (fun n a ↦ mesoscopicGridSite_le (b n) (hb n) (t a)) hTime
  obtain ⟨hS₀,hPhys⟩ := tendsto_ringWindowPhysicalCommonScaleArcLogMassVector_near_origin
    m k hk hWidth hA₀ hA.le hLower hUpper r hr hRadius U hU hSub hCount left
    (fun n ↦ (b n).val) hb hBlock hRate s ℓ (fun n a ↦ mesoscopicGridSite_pos _ _ _)
    (fun n a ↦ mesoscopicGridSite_le _ _ _) (fun a ↦ (t a:ℝ)) ht hTime O hOverlap
  let G (n : ℕ) := ringFamilyEuclideanEval branch (τ n)
  have hRead := tendsto_probabilityMeasure_map_of_varying_readout hR
    (fun n ↦ G (θ n)) (fun n ↦ (G (θ n)).continuous.measurable) G₀ G₀.continuous (by
      intro ξ hξ p q hp
      have h : Tendsto (fun n a ↦ p n (branch a) (τ (θ (ξ n)) a))
          atTop (𝓝 (fun a ↦ q (branch a) (t a))) := by
        apply tendsto_pi_nhds.mpr
        intro a
        exact continuous_eval.continuousAt.tendsto.comp
          (((continuous_apply (branch a)).continuousAt.tendsto.comp hp).prodMk_nhds
            ((hτ a).comp (hθ.comp hξ)))
      exact (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).continuousAt.tendsto.comp h)
  have hPhys' := (hPhys.comp hθ).congr' ((hθ.eventually hCount).mono fun n hn ↦
    (ringWindowCircleMesoscopicLogPathFamilyProbability_map_grid_eval
      (m (θ n)) (k (θ n)) (hk (θ n)) (left (θ n))
      (hU (θ n)) (fun z hz ↦ (hSub (θ n) z hz).trans (hr' (θ n))) hn
      (b (θ n)) (i (θ n)) (hb (θ n)) (ℓ (θ n)) (fun _ ↦ mesoscopicGridSite_le _ _ _) branch).symm)
  change R.map G₀ = S.map G₀
  rw [show S.map G₀ = _ from map_independentBrownianFamily_euclideanEval branch t hS₀]
  exact tendsto_nhds_unique hRead hPhys'

end NHBandPoisson
