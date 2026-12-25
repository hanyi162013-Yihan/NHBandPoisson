module

public import NHBandPoisson.CriticalRingWindowMarkedLogPathFamilyGridLaw
public import NHBandPoisson.CriticalRingWindowDisjointMesoscopicLogPathFamilies

/-! The whole circle profile and the independent Brownian limits of
disjoint growing log paths have a joint product limit. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology Matrix

namespace NHBandPoisson

local notation "Segment" => C(unitInterval, ℝ)

set_option maxHeartbeats 29000000 in
theorem tendsto_ringWindowMassDisjointMesoscopicLogPathFamilyProbability_of_profileLimit
    {J : Type*} [Fintype J] [DecidableEq J]
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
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
      (ringArcBonds (i n c) (b n)))) 
    {Q : ProbabilityMeasure Segment}
    (hQ : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n))
      atTop (𝓝 Q)) :
    Tendsto (fun n ↦ ringWindowMassMesoscopicLogPathFamilyProbability (W := m n+2) (k n) (left n) (U n)
      (b n) (fun j ↦ (blockCoordinate (i n j):UnitAddCircle)))
      atTop (𝓝 (Q.prod (criticalRingLocalBrownianFamilyLaw J))) := by
  let B := criticalRingLocalBrownianFamilyLaw J
  let S := Q.prod B
  let P (n : ℕ) := ringWindowMassMesoscopicLogPathFamilyProbability (W := m n+2) (k n) (left n) (U n)
    (b n) (fun j ↦ (blockCoordinate (i n j):UnitAddCircle))
  have hMark : Tendsto (fun n ↦ (P n).map Prod.fst) atTop (𝓝 Q) :=
    hQ.congr (fun n ↦ (ringWindowMassMesoscopicLogPathFamilyProbability_map_fst _ _ _ _ _).symm)
  have hPaths : Tendsto (fun n ↦ (P n).map Prod.snd) atTop (𝓝 B) :=
    (tendsto_ringWindowCircleDisjointMesoscopicLogPathFamilyProbability_near_origin
      m k hk hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left b hb hBlock hRate i hDisjoint).congr
      (fun n ↦ (ringWindowMassMesoscopicLogPathFamilyProbability_map_snd _ _ _ _ _).symm)
  have hT := isTightMeasureSet_range_of_marginals_tendsto P hMark hPaths
  have hC := isCompact_closure_of_isTightMeasureSet (S := range P) hT
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨R,_,φ,hφ,hR⟩ := hC.isSeqCompact (x := P ∘ ψ) (fun n ↦ subset_closure (mem_range_self _))
  let θ := ψ ∘ φ
  have hθ : Tendsto θ atTop atTop := hψ.comp hφ.tendsto_atTop
  change Tendsto (fun n ↦ P (θ n)) atTop (𝓝 R) at hR
  refine ⟨φ,?_⟩
  have hR₂ : R.map Prod.snd = B := tendsto_nhds_unique
    ((ProbabilityMeasure.continuous_map continuous_snd).continuousAt.tendsto.comp hR) (hPaths.comp hθ)
  have hSB : S.map Prod.snd = B := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((Q : Measure Segment).prod (B : Measure (J → Segment))).map Prod.snd = (B : Measure (J → Segment))
    rw [Measure.map_snd_prod,measure_univ,one_smul]
  have hZero (T : ProbabilityMeasure (Segment × (J → Segment))) (hT : T.map Prod.snd = B) :
      ∀ᵐ p ∂(T : Measure (Segment × (J → Segment))), ∀ j, p.2 j 0 = 0 := by
    apply ae_all_iff.mpr
    intro j
    let F (p : Segment × (J → Segment)) := p.2 j
    have hF : Measurable F := (measurable_pi_apply j).comp measurable_snd
    apply ae_path_zero_of_map_eq_brownian T F hF
    have he := congrArg (fun μ : ProbabilityMeasure (J → Segment) ↦
      (μ : Measure (J → Segment)).map (Function.eval j)) hT
    apply ProbabilityMeasure.toMeasure_injective
    change ((T : Measure (Segment × (J → Segment))).map Prod.snd).map (Function.eval j) =
      (B : Measure (J → Segment)).map (Function.eval j) at he
    rw [Measure.map_map (measurable_pi_apply j) measurable_snd] at he
    exact he.trans (congrArg ProbabilityMeasure.toMeasure (criticalRingLocalBrownianFamilyLaw_map_eval j))
  suffices hEq : R = S by
    change Tendsto (fun n ↦ P (θ n)) atTop (𝓝 S)
    rwa [← hEq]
  apply eq_of_marked_positive_dyadic_family_evals R S (hZero R hR₂) (hZero S hSB)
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
  let X := normalizedMesoscopicArcCovariance (fun a ↦ (t a:ℝ)) O
  have hX := (tendsto_ringWindowPhysicalScaledArcLogMassChordVector_near_origin
    m k hk hWidth hA₀ hA.le hLower hUpper r hr hRadius U hU hSub hCount left
    (fun n ↦ (b n).val) hb hBlock hRate s ℓ (fun n a ↦ mesoscopicGridSite_pos _ _ _)
    (fun n a ↦ mesoscopicGridSite_le _ _ _) (fun a ↦ (t a:ℝ)) ht hTime O hOverlap).1
  have hMarked := tendsto_ringWindowMassProfileArcLogMassChordVectorProbability_of_profileLimit
    m k hk hK hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left
    (fun n ↦ (b n).val) hb hBlock hRate s ℓ (fun n a ↦ mesoscopicGridSite_pos _ _ _)
    (fun n a ↦ mesoscopicGridSite_le _ _ _) (fun a ↦ (t a:ℝ)) ht hTime O hOverlap hQ
  let E := EuclideanSpace ℝ I
  let a (n : ℕ) (u : I) := Real.sqrt (((ℓ n u).val:ℝ)/((b n).val:ℝ))
  let a₀ (u : I) := Real.sqrt (t u:ℝ)
  let D (n : ℕ) := Prod.map id (gaussianDiagonalMap (a n)) (α₁ := Segment)
  let D₀ := Prod.map id (gaussianDiagonalMap a₀) (α₁ := Segment)
  have hD (n : ℕ) : Continuous (D n) := continuous_id.prodMap (gaussianDiagonalMap _).continuous
  have hD₀ : Continuous D₀ := continuous_id.prodMap (gaussianDiagonalMap _).continuous
  have hScaled := tendsto_probabilityMeasure_map_of_varying_readout hMarked D
    (fun n ↦ (hD n).measurable) D₀ hD₀ (by
      intro ξ hξ p q hp
      have hEval : Tendsto (fun n u ↦ a (ξ n) u*(p n).2 u)
          atTop (𝓝 (fun u ↦ a₀ u*q.2 u)) := by
        apply tendsto_pi_nhds.mpr
        intro u
        exact ((Real.continuous_sqrt.continuousAt.tendsto.comp (hTime u)).comp hξ).mul
          ((PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) u).continuousAt.tendsto.comp
            (continuous_snd.continuousAt.tendsto.comp hp))
      have h := (continuous_fst.continuousAt.tendsto.comp hp).prodMk_nhds
        ((PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).continuousAt.tendsto.comp hEval)
      have hEq (n : ℕ) : (D (ξ n) (p n)).2 = WithLp.toLp 2 (fun u ↦ a (ξ n) u*(p n).2 u) := by
        ext u
        exact gaussianDiagonalMap_apply _ _ _
      have hEq₀ : (D₀ q).2 = WithLp.toLp 2 (fun u ↦ a₀ u*q.2 u) := by
        ext u
        exact gaussianDiagonalMap_apply _ _ _
      rw [show D₀ q = (q.1,(D₀ q).2) from rfl,hEq₀]
      exact h.congr fun n ↦ congrArg (fun y ↦ ((p n).1,y)) (hEq n).symm)
  have hDiag := gaussianDiagonalCovariance_normalizedMesoscopicArc (fun a ↦ (t a:ℝ)) O ht
  have hPSD : ((3/2:ℝ) • O).PosSemidef := hDiag ▸ gaussianDiagonalCovariance_posSemidef a₀ hX
  have hDmap : (Q.prod (centeredMultivariateGaussianProbability X)).map D₀ =
      S.map (Prod.map id G₀) := by
    change (Q.prod (centeredMultivariateGaussianProbability X)).map (Prod.map id (gaussianDiagonalMap a₀)) =
      (Q.prod B).map (Prod.map id G₀)
    rw [← ProbabilityMeasure.map_prod_map Q (centeredMultivariateGaussianProbability X) measurable_id
      (gaussianDiagonalMap a₀).continuous.measurable,
      ← ProbabilityMeasure.map_prod_map Q B measurable_id G₀.continuous.measurable,
      map_centeredMultivariateGaussianProbability_diagonal a₀ hX,
      show B.map G₀ = _ from map_independentBrownianFamily_euclideanEval branch t hPSD]
    exact congrArg ((Q.map id).prod) (congrArg centeredMultivariateGaussianProbability hDiag)
  change Tendsto _ atTop (𝓝 ((Q.prod (centeredMultivariateGaussianProbability X)).map D₀)) at hScaled
  rw [hDmap] at hScaled
  let G (n : ℕ) := Prod.map id (ringFamilyEuclideanEval branch (τ n)) (α₁ := Segment)
  have hG (n : ℕ) : Continuous (G n) :=
    continuous_id.prodMap (ringFamilyEuclideanEval branch (τ n)).continuous
  have hRead := tendsto_probabilityMeasure_map_of_varying_readout hR (fun n ↦ G (θ n))
    (fun n ↦ (hG (θ n)).measurable) (Prod.map id G₀)
    (continuous_id.prodMap G₀.continuous) (by
      intro ξ hξ p q hp
      have h : Tendsto (fun n u ↦ (p n).2 (branch u) (τ (θ (ξ n)) u))
          atTop (𝓝 (fun u ↦ q.2 (branch u) (t u))) := by
        apply tendsto_pi_nhds.mpr
        intro u
        exact continuous_eval.continuousAt.tendsto.comp
          ((((continuous_apply (branch u)).comp continuous_snd).continuousAt.tendsto.comp hp).prodMk_nhds
            ((hτ u).comp (hθ.comp hξ)))
      exact (continuous_fst.continuousAt.tendsto.comp hp).prodMk_nhds
        ((PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).continuousAt.tendsto.comp h))
  have hRead' := (hScaled.comp hθ).congr fun n ↦
    (ringWindowMassMesoscopicLogPathFamilyProbability_map_grid_eval_eq_rescale
      (W := m (θ n)+2) (k (θ n)) (left (θ n)) (U (θ n)) (b (θ n)) (i (θ n)) (hb (θ n))
      (ℓ (θ n)) (fun _ ↦ mesoscopicGridSite_le _ _ _) (fun _ ↦ mesoscopicGridSite_pos _ _ _) branch).symm
  exact tendsto_nhds_unique hRead hRead'

end NHBandPoisson
