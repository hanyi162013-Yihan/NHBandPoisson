module

public import NHBandPoisson.CrossoverWickChannelOpenGridLimit

/-! The Gaussian limit of each retained Wick sum factors from
the joint open-path grid law. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory

namespace NHBandPoisson

def crossoverChannelGaussianProbability (I : Type*) [Fintype I] (L : ℕ) :
    ProbabilityMeasure (Fin L × I → ℝ) :=
  ⟨Measure.pi (fun _ : Fin L × I ↦ gaussianReal 0 1),inferInstance⟩

def crossoverChannelIidOpenGrid {I : Type*} {r : ℕ} (l : ℕ) (t : Fin (r+1) → unitInterval)
    (x : Fin (l+1) × I → ℝ) (j : Fin (r+1)) (g : I) : ℝ :=
  crossoverIidGaussianOpenGridEval l (t j) (fun i ↦ x (i,g))

theorem measurable_crossoverChannelIidOpenGrid {I : Type*} {r : ℕ} (l : ℕ) (t : Fin (r+1) → unitInterval) :
    Measurable (crossoverChannelIidOpenGrid (I := I) l t) := by
  apply measurable_pi_iff.mpr
  intro j
  apply measurable_pi_iff.mpr
  intro g
  have hZ : Measurable (fun x : Fin (l+1) × I → ℝ ↦ WithLp.toLp 2 (fun i : Fin (l+1) ↦ x (i,g))) :=
    (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i,g))
  exact (continuous_eval_const (t j)).measurable.comp
    ((quadraticOpenInterpolatedPath _ _).continuous.measurable.comp hZ)

set_option maxHeartbeats 8300000 in
theorem exists_tendsto_crossoverRetainedChannelWick_iidOpenGrid_productLaw
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {r kept gap : ℕ} (hd : 0<kept+gap)
    (t : Fin (r+1) → unitInterval) (ht : StrictMono t) (h₀ : t 0=0) (h₁ : t (Fin.last r)=1)
    {K : Type*} (B : Finset K) (a : K → Fin 3 → ℕ) (b : K → Fin 3 → I) (c : K → ℝ)
    (ha : ∀ g ∈ B, ∀ j, a g j≤gap) (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) :
    let μ n := crossoverChannelGaussianProbability I (l n+1)
    let Z n := crossoverChannelIidOpenGrid (I := I) (l n) t
    let R n := crossoverNormalizedChannelWickSumOn B a b c (crossoverRetainedWickSites (l n+1) kept gap)
    ∃ (G : ProbabilityMeasure ℝ) (Q : ProbabilityMeasure (Fin (r+1) → I → ℝ)),
      Tendsto (fun n ↦ (μ n).map (fun x ↦ (R n x,Z n x))) atTop (𝓝 (G.prod Q)) ∧
      Tendsto (fun n ↦ (μ n).map (Z n)) atTop (𝓝 Q) := by
  intro μ Z R
  let X (n : ℕ) (x : Fin (l n+1) × I → ℝ) := (R n x, Z n x)
  have hX (n : ℕ) : Measurable (X n) :=
    (measurable_crossoverNormalizedChannelWickSumOn _ _ _ _ _).prodMk (measurable_crossoverChannelIidOpenGrid _ _)
  let d := kept+gap
  let u := crossoverChannelWickBlockLabels (kept := kept) (gap := gap) a b
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ (Option I))
    (crossoverWickBlockJointVectorCovariance (Finset.univ ×ˢ B) u (fun p ↦ c p.2) (crossoverGaussianChannelBlockWeight d))
  let η := Measure.pi (fun _ : Fin r ↦ ν)
  let w (i : Fin r) := Real.sqrt (((t i.succ:ℝ)-(t i.castSucc:ℝ))/(d:ℝ))
  let F := crossoverWickVectorIntervalProjection (J := I) w (@crossoverWickPrefixGridProjection r)
  have h := tendstoInDistribution_crossoverRetainedChannelWick_with_iidOpenGrid hd t ht h₀ h₁ B a b c ha l hl
  have hF : AEMeasurable F η := h.aemeasurable_limit
  let P : ProbabilityMeasure (ℝ × (Fin (r+1) → I → ℝ)) :=
    ⟨η.map F, (Measure.isProbabilityMeasure_map_iff hF).mpr inferInstance⟩
  let G := P.map Prod.fst
  let Q := P.map Prod.snd
  have hP : Tendsto (fun n ↦ (μ n).map (X n)) atTop (𝓝 P) := by
    refine h.tendsto.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    rfl
  have hInd : IndepFun (fun x ↦ (F x).1) (fun x ↦ (F x).2) η :=
    indepFun_crossoverWickBlockVectorIntervalProjection (Finset.univ ×ˢ B) u
      (fun p ↦ c p.2) (crossoverGaussianChannelBlockWeight d) w crossoverWickPrefixGridProjection
  have hProd : P = G.prod Q := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [G,Q,ProbabilityMeasure.toMeasure_prod,ProbabilityMeasure.toMeasure_map]
    change η.map F = ((η.map F).map Prod.fst).prod ((η.map F).map Prod.snd)
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hF,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hF]
    exact hInd.map_prod_eq_prod_map_map (measurable_fst.comp_aemeasurable hF)
      (measurable_snd.comp_aemeasurable hF)
  refine ⟨G,Q,hProd ▸ hP, ?_⟩
  refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP continuous_snd).congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  exact Measure.map_map measurable_snd (hX n)

end NHBandPoisson
