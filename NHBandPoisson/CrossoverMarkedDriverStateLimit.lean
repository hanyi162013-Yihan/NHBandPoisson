module

public import NHBandPoisson.CrossoverMarkedDriverStateBase
public import NHBandPoisson.CrossoverMarkedQuadraticRankLimit

/-! The marked closed-state limit follows by carrying future free paths
through the preceding ranks of the actual recursive driver. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "B" => C(unitInterval,ℝ)
local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × C(unitInterval,Fin k → Fin k → ℂ)
local notation "Z[" k "]" => (X[k] × B) × ℝ
local notation "H[" k "]" => (Fin k × Fin 2) → B
local notation "K[" k "]" => GinibreHermitianComponent k
local notation "Y[" k "," n "]" => CrossoverHierarchicalFrameDrivers n k
local notation "D[" k "," n "]" => EuclideanSpace ℝ (Fin (n+1) × (Fin k × Fin 2))

private theorem map_prod_rank_split {M A C : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace C] (G : ProbabilityMeasure M) (P : ProbabilityMeasure A)
    (Q : ProbabilityMeasure C) :
    (G.prod (P.prod Q)).map (fun p ↦ ((p.1,p.2.2),p.2.1)) = (G.prod Q).prod P := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  let μ := (G : Measure M)
  let ν := (P : Measure A)
  let ξ := (Q : Measure C)
  let E := (MeasurableEquiv.prodAssoc : (M × C) × A ≃ᵐ M × (C × A)).symm
  exact ((measurePreserving_prodAssoc μ ξ ν).symm E.symm |>.comp
    ((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν) (ν := ξ)))).map_eq

private theorem map_prod_rank_reassemble {M A C E F : Type*}
    [MeasurableSpace M] [MeasurableSpace A] [MeasurableSpace C] [MeasurableSpace E] [MeasurableSpace F]
    (G : ProbabilityMeasure M) (P : ProbabilityMeasure A) (Q : ProbabilityMeasure C)
    (R : ProbabilityMeasure E) (f : E × A → F) (hf : Measurable f) :
    ((G.prod (P.prod Q)).prod R).map (fun p ↦ (p.1.1,(f (p.2,p.1.2.1),p.1.2.2))) =
      G.prod (((R.prod P).map f).prod Q) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  let μ := (G : Measure M)
  let ν := (P : Measure A)
  let ξ := (Q : Measure C)
  let ζ := (R : Measure E)
  have hA := measurePreserving_prodAssoc μ (ν.prod ξ) ζ
  have hB := (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν.prod ξ) (ν := ζ))
  have hC := (MeasurePreserving.id μ).prod
    ((measurePreserving_prodAssoc ζ ν ξ).symm MeasurableEquiv.prodAssoc)
  have hD : MeasurePreserving f (ζ.prod ν) ((ζ.prod ν).map f) := ⟨hf,rfl⟩
  exact ((MeasurePreserving.id μ).prod (hD.prod (MeasurePreserving.id ξ))).comp
    (hC.comp (hB.comp hA)) |>.map_eq

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 8000000 in
theorem exists_tendsto_crossoverMarkedClosedStateAndReturn
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ → ℕ) (hL : Tendsto l atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 0 < W n)
    (hτ : 0 < τ) (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (k : ℕ) :
    ∀ {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M]
      [SecondCountableTopology M] [Nonempty M]
      (ρ : ∀ n, ProbabilityMeasure (M × Y[k+1,l n])) (G : ProbabilityMeasure M),
      (∀ n, (ρ n).map Prod.snd = crossoverHierarchicalFrameDriverProbability (l n) (q n) (W n) (k+1)) →
      (let T := 3 * τ / (2 * (1-q₀))
       Tendsto (fun n ↦ (ρ n).map (Prod.map id
         (crossoverFreeDriverPath (l n) (k+1) (ginibreCyclicComplexRowCovariance (l n) (q n) (W n)))))
         atTop (𝓝 (G.prod (crossoverBrownianFramePaths (k+1) T)))) →
      ∃ Q : ProbabilityMeasure (X[k+1] × ℝ), (∀ᵐ p : X[k+1] × ℝ ∂(Q : Measure (X[k+1] × ℝ)), 0 < p.2) ∧
        Tendsto (fun n ↦ (ρ n).map (Prod.map id (crossoverDriverClosedStateWithReturn (l n) (k+1) (q n) (W n))))
          atTop (𝓝 (G.prod Q)) := by
  let T := 3 * τ / (2 * (1-q₀))
  have hT : 0 < T := by dsimp [T]; positivity
  let J n := ginibreCyclicComplexRowCovariance (l n) (q n) (W n)
  induction k with
  | zero =>
    intro M _ _ _ _ _ _ ρ G _ h
    exact exists_tendsto_crossoverMarkedClosedStateAndReturn_rankOne l hL q W T ρ G h
  | succ k ih =>
    intro M _ _ _ _ _ _ ρ G hMarg hMarked
    let j := k+1
    let U := B × H[j]
    let A := crossoverBrownianFreeDriverLaw T
    let B₀ := ProbabilityMeasure.pi (fun _ : Fin j × Fin 2 ↦ crossoverBrownianFreeDriverLaw (T/2))
    let β := A.prod B₀
    let H (n : ℕ) := crossoverFreeDriverPath (l n) (j+1) (J n)
    let H₀ (n : ℕ) := crossoverFreeDriverPath (l n) j (J n)
    let S := crossoverFreeDriverPathSplit j
    let θ (n : ℕ) (p : M × Y[j+1,l n]) := ((p.1,(S (H n p.2)).2),p.2.1)
    have hH (n : ℕ) : Measurable (H n) := measurable_crossoverFreeDriverPath _ _ _
    have hH₀ (n : ℕ) : Measurable (H₀ n) := measurable_crossoverFreeDriverPath _ _ _
    have hS : Continuous S := continuous_crossoverFreeDriverPathSplit j
    have hθ (n : ℕ) : Measurable (θ n) := (measurable_fst.prodMk
      (hS.measurable.snd.comp ((hH n).comp measurable_snd))).prodMk measurable_snd.fst
    let ρ₀ n := (ρ n).map (θ n)
    have hMarg₀ (n : ℕ) : (ρ₀ n).map Prod.snd =
        crossoverHierarchicalFrameDriverProbability (l n) (q n) (W n) j := by
      change ((ρ n).map (θ n)).map Prod.snd = _
      rw [probabilityMeasure_map_comp _ (hθ n) measurable_snd]
      let π (p : Y[j+1,l n]) : Y[j,l n] := p.1
      have hπ : Measurable π := measurable_fst
      change (ρ n).map (π ∘ Prod.snd) = _
      rw [← probabilityMeasure_map_comp (ρ n) measurable_snd hπ, hMarg n]
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      let η := quadraticRingReferenceGaussian (q n) (W n) (l n+1)
      let ξ := gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := j) (J n))
      let _ : IsProbabilityMeasure η := by unfold η quadraticRingReferenceGaussian; infer_instance
      let _ : IsProbabilityMeasure ξ := by unfold ξ gaussianProperComplex; infer_instance
      change ((crossoverHierarchicalFrameDriverLaw (l n) (q n) (W n) j).prod (η.prod ξ)).map Prod.fst = _
      rw [Measure.map_fst_prod, measure_univ, one_smul]
      rfl
    let L (p : M × (K[j+1] → B)) := ((p.1,(S p.2).2),(S p.2).1)
    have hL' : Continuous L := (continuous_fst.prodMk (hS.snd.comp continuous_snd)).prodMk
      (hS.fst.comp continuous_snd)
    have hProduct : (G.prod (crossoverBrownianFramePaths (j+1) T)).map L =
        (G.prod β).prod (crossoverBrownianFramePaths j T) := by
      let R (p : M × ((K[j] → B) × U)) := ((p.1,p.2.2),p.2.1)
      have hR : Measurable R := (measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst
      change (G.prod (crossoverBrownianFramePaths (j+1) T)).map (R ∘ Prod.map id S) = _
      rw [← probabilityMeasure_map_comp _ (measurable_id.prodMap hS.measurable) hR,
        ← ProbabilityMeasure.map_prod_map _ _ measurable_id hS.measurable,
        show G.map id = G from ProbabilityMeasure.toMeasure_injective Measure.map_id]
      have hs : (crossoverBrownianFramePaths (j+1) T).map S =
          (crossoverBrownianFramePaths j T).prod β := map_crossoverFreeDriverPathSplit_brownian j hT.le
      rw [hs]
      exact map_prod_rank_split G (crossoverBrownianFramePaths j T) β
    have hθLim : Tendsto (fun n ↦ (ρ₀ n).map (Prod.map id (H₀ n))) atTop
        (𝓝 ((G.prod β).prod (crossoverBrownianFramePaths j T))) := by
      have hStart : Tendsto (fun n ↦ (ρ n).map (Prod.map id (H n))) atTop
          (𝓝 (G.prod (crossoverBrownianFramePaths (j+1) T))) := hMarked
      have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hStart hL'
      rw [hProduct] at h
      refine h.congr fun n ↦ ?_
      rw [probabilityMeasure_map_comp _ (measurable_id.prodMap (hH n)) hL'.measurable,
        probabilityMeasure_map_comp _ (hθ n) (measurable_id.prodMap (hH₀ n))]
      congr 1
      funext p
      have h := congrArg Prod.fst (crossoverFreeDriverPathSplit_succ (l n) j (J n) p.2)
      change ((p.1,(S (H n p.2)).2),(S (H n p.2)).1) =
        ((p.1,(S (H n p.2)).2), H₀ n p.2.1)
      rw [h]
    obtain ⟨Q, hQ, hLower⟩ := ih ρ₀ (G.prod β) hMarg₀ hθLim
    let f (p : (X[j] × ℝ) × B) : Z[j] :=
      ((p.1.1,(1/2:ℝ) • unitIntervalBridge p.2),p.1.2)
    have hf : Continuous f := (continuous_fst.fst.prodMk
      ((continuous_unitIntervalBridge.comp continuous_snd).const_smul (1/2:ℝ))).prodMk continuous_fst.snd
    let fMark (p : (M × U) × (X[j] × ℝ)) := (p.1.1,(f (p.2,p.1.2.1),p.1.2.2))
    have hfMark : Continuous fMark := continuous_fst.fst.prodMk
      ((hf.comp (continuous_snd.prodMk continuous_fst.snd.fst)).prodMk continuous_fst.snd.snd)
    let V n := crossoverFrozenDriverRankInput j (l n) (q n) (W n)
    let ρ₁ n := (ρ n).map (Prod.map id (V n))
    have hV (n : ℕ) : Measurable (V n) := measurable_crossoverFrozenDriverRankInput _ _ _ _
    let μ n := ((ρ₁ n).map Prod.snd).map Prod.fst
    let μ₀ := (Q.prod A).map f
    have hSub (n : ℕ) : (ρ₁ n).map Prod.snd = (μ n).prod (crossoverQuadraticDriverLaw j (l n) (q n) (W n)) := by
      have h : (ρ₁ n).map Prod.snd = (crossoverHierarchicalFrameDriverProbability (l n) (q n) (W n) (j+1)).map (V n) := by
        change ((ρ n).map (Prod.map id (V n))).map Prod.snd = _
        rw [probabilityMeasure_map_comp _ (measurable_id.prodMap (hV n)) measurable_snd]
        change (ρ n).map (V n ∘ Prod.snd) = _
        rw [← probabilityMeasure_map_comp _ measurable_snd (hV n), hMarg n]
      simpa only [μ,h] using map_crossoverFrozenDriverRankInput_prod j (l n) (hq n) hδ (hBulk n) (hW n)
    have hMixed : Tendsto (fun n ↦ (ρ₁ n).map (Prod.map id (Prod.map id
        (crossoverCyclicComplexDriverPaths (k := j) (n := l n))))) atTop (𝓝 (G.prod (μ₀.prod B₀))) := by
      have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hLower hfMark
      have hTarget : ((G.prod β).prod Q).map fMark = G.prod (μ₀.prod B₀) :=
        map_prod_rank_reassemble G A B₀ Q f hf.measurable
      rw [hTarget] at h
      refine h.congr fun n ↦ ?_
      have hc : Measurable (crossoverDriverClosedStateWithReturn (l n) j (q n) (W n)) :=
        measurable_crossoverDriverClosedStateWithReturn _ _ _ _
      have hG := (continuous_crossoverCyclicComplexDriverPaths j (l n)).measurable
      rw [probabilityMeasure_map_comp _ (measurable_id.prodMap hc) hfMark.measurable,
        probabilityMeasure_map_comp _ (hθ n) ((hfMark.measurable).comp (measurable_id.prodMap hc)),
        probabilityMeasure_map_comp _ (measurable_id.prodMap (hV n)) (measurable_id.prodMap (measurable_id.prodMap hG))]
      congr 1
      funext p
      have hSplit := crossoverFreeDriverPathSplit_succ (l n) j (J n) p.2
      have hD := crossoverLogDiagonalDriver_eq_closedPath (l n) p.2.2.1
      change (p.1,(f (crossoverDriverClosedStateWithReturn (l n) j (q n) (W n) p.2.1,
        (S (H n p.2)).2.1),(S (H n p.2)).2.2)) =
        (p.1,((V n p.2).1,crossoverCyclicComplexDriverPaths (V n p.2).2))
      rw [show S (H n p.2) = _ from hSplit]
      unfold f V crossoverFrozenDriverRankInput
      rw [hD]
    have hμ : Tendsto μ atTop (𝓝 μ₀) := by
      let G' (p : M × (Z[j] × H[j])) := p.2.1
      have hG' : Continuous G' := continuous_snd.fst
      have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hMixed hG'
      have hTarget : (G.prod (μ₀.prod B₀)).map G' = μ₀ := by
        change (G.prod (μ₀.prod B₀)).map (Prod.fst ∘ Prod.snd) = _
        rw [← probabilityMeasure_map_comp _ measurable_snd measurable_fst,
          ProbabilityMeasure.map_snd_prod, ProbabilityMeasure.map_fst_prod]
      rw [hTarget] at h
      refine h.congr fun n ↦ ?_
      rw [probabilityMeasure_map_comp _
        (measurable_id.prodMap (measurable_id.prodMap (continuous_crossoverCyclicComplexDriverPaths j (l n)).measurable))
        hG'.measurable]
      change (ρ₁ n).map (Prod.fst ∘ Prod.snd) = _
      exact (probabilityMeasure_map_comp _ measurable_snd measurable_fst).symm
    have hPos : ∀ᵐ p : Z[j] ∂(μ₀ : Measure (Z[j])), 0 < p.2 := by
      change ∀ᵐ p : Z[j] ∂(Q.prod A : Measure ((X[j] × ℝ) × B)).map f, 0 < p.2
      rw [ae_map_iff hf.measurable.aemeasurable (measurableSet_lt measurable_const measurable_snd)]
      exact (measurePreserving_fst (μ := (Q : Measure (X[j] × ℝ))) (ν := (A : Measure B))).quasiMeasurePreserving.ae hQ
    have ht : T/2 = 3*(τ/2)/(2*(1-q₀)) := by dsimp [T]; ring
    rw [show B₀ = _ from congrArg (fun t ↦ ProbabilityMeasure.pi (fun _ : Fin j × Fin 2 ↦
      crossoverBrownianFreeDriverLaw t)) ht] at hMixed
    obtain ⟨R, hR, hGain⟩ := exists_tendsto_crossoverMarkedQuadraticRankWithAccumulatedReturn j (by simp [j])
      q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio μ hμ hPos ρ₁ G hSub hMixed
    refine ⟨R,hR,hGain.congr fun n ↦ ?_⟩
    have hZ := measurable_crossoverQuadraticRankWithAccumulatedReturn j (l n) (q n) (W n)
    rw [probabilityMeasure_map_comp _ (measurable_id.prodMap (hV n)) (measurable_id.prodMap hZ)]
    congr 1
    funext p
    have hStep := crossoverClosedDriverStateAndReturn_succ j (l n) (hq n) hδ hδ' (hBulk n) (hW n) p.2
    exact Prod.ext (by rfl : p.1 = p.1) hStep.symm

end NHBandPoisson
