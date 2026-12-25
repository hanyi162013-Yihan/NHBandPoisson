module

public import NHBandPoisson.CrossoverSingletonLocationKernel

/-! Couple the singleton truncation of any count law to the Poisson
vector whose coordinate rates are the corresponding singleton masses. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

private theorem disjoint_unitCountVector_cells :
    Pairwise (fun i j : I ↦ Disjoint ({unitCountVector i} : Set (I → ℕ)) {unitCountVector j}) :=
  fun _ _ hij ↦ Set.disjoint_singleton.mpr (fun h ↦ hij (unitCountVector_injective h))

theorem crossoverLocatedBernoulliCountLaw_eq_truncate
    (μ : Kernel Ω (I → ℕ)) [IsMarkovKernel μ] (x : Ω) :
    crossoverLocatedBernoulliCountLaw (crossoverSingletonProbability μ x)
      (crossoverSingletonLocationKernel μ x) (fun i ↦ {unitCountVector i}) =
      (μ x).map truncateCountVector := by
  classical
  let V := (I → ℕ)
  let U : Set V := range unitCountVector
  let p := crossoverSingletonProbability μ x
  let ν := crossoverSingletonLocationKernel μ x
  let ξ := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let C (s : ℕ × (ℕ → V)) (i : I) := poissonIIDNatWindowCount {unitCountVector i} s
  let F (v : V) (i : I) : ℕ := if v=unitCountVector i then 1 else 0
  have hU : MeasurableSet U := U.to_countable.measurableSet
  have hC : Measurable C := Measurable.of_eval (fun _ ↦ measurable_poissonIIDNatWindowCount (measurableSet_singleton _))
  have hF : Measurable F := Measurable.of_discrete
  have h₁ : C ∘ Prod.mk 1 = F ∘ (fun w : ℕ → V ↦ w 0) := by
    funext w i
    simp only [Function.comp_apply,C,F,poissonIIDNatWindowCount,Finset.range_one,mem_singleton_iff]
    rw [Finset.filter_singleton]
    split_ifs <;> simp_all
  have h₀ : C ∘ Prod.mk 0 = fun _ ↦ 0 := by
    funext w i
    simp [C,poissonIIDNatWindowCount]
  have hCoef : (unitInterval.toNNReal (unitInterval.symm p):ℝ≥0∞)=μ x Uᶜ := by
    rw [← ENNReal.ofReal_coe_nnreal,unitInterval.coe_toNNReal,unitInterval.coe_symm_eq]
    change ENNReal.ofReal (1-(μ x).real U)=_
    rw [← probReal_compl_eq_one_sub hU]
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hFᵤ (v : V) (hv : v∈U) : F v=v := by
    obtain ⟨j,rfl⟩ := hv
    funext i
    by_cases hi : i=j
    · subst i
      simp [F]
    · rw [unitCountVector_apply_of_ne hi]
      exact ite_eq_right (fun h ↦ hi (unitCountVector_injective h).symm)
  have hTruncᵤ (v : V) (hv : v∈U) : truncateCountVector v=v := by
    have h : v∈atMostOneCountSupport I := mem_insert_of_mem _ hv
    exact ite_eq_left h
  have hTrunc₀ (v : V) (hv : v∈Uᶜ) : truncateCountVector v=0 := by
    by_cases h : v=0
    · subst v
      simp [truncateCountVector]
    · have he : v∉atMostOneCountSupport I := by
        rw [atMostOneCountSupport,mem_insert_iff,not_or]
        exact ⟨h,hv⟩
      exact ite_eq_right he
  have hSplit : (μ x).map truncateCountVector = (μ x).restrict U + (μ x Uᶜ) • Measure.dirac 0 := by
    calc
      _ = (((μ x).restrict U)+((μ x).restrict Uᶜ)).map truncateCountVector := by
        rw [add_comm,Measure.restrict_compl_add_restrict hU]
      _ = _ := by
        rw [Measure.map_add _ _ (Measurable.of_discrete : Measurable (truncateCountVector (I:=I)))]
        congr 1
        · rw [Measure.map_congr (f:=truncateCountVector) (g:=id) ((ae_restrict_mem hU).mono hTruncᵤ),
            Measure.map_id]
        · rw [Measure.map_congr (f:=truncateCountVector) (g:=fun _ ↦ 0)
            ((ae_restrict_mem hU.compl).mono hTrunc₀),Measure.map_const,Measure.restrict_apply_univ]
  change ((bernoulliMeasure (1:ℕ) 0 p).prod ξ).map C = _
  rw [bernoulliMeasure_def,Measure.add_prod,Measure.prod_smul_left,Measure.prod_smul_left,
    Measure.map_add _ _ hC,Measure.map_smul _ hC.aemeasurable,Measure.map_smul _ hC.aemeasurable,
    Measure.dirac_prod,Measure.dirac_prod,Measure.map_map hC measurable_prodMk_left,
    Measure.map_map hC measurable_prodMk_left,h₁,h₀,
    ← Measure.map_map hF (measurable_pi_apply 0),Measure.infinitePi_map_eval,Measure.map_const,
    measure_univ,one_smul]
  change (unitInterval.toNNReal p:ℝ≥0∞) • ν.map F +
    (unitInterval.toNNReal (unitInterval.symm p):ℝ≥0∞) • Measure.dirac 0 = _
  rw [hCoef, ← Measure.map_smul _ hF.aemeasurable,
    smul_crossoverSingletonLocationKernel,hSplit]
  rw [Measure.map_congr (f:=F) (g:=id) ((ae_restrict_mem hU).mono hFᵤ),Measure.map_id]

def crossoverSingletonPoissonKernel (μ : Kernel Ω (I → ℕ)) [IsMarkovKernel μ] :
    Kernel Ω ((I → ℕ) × (I → ℕ)) :=
  crossoverLocatedBernoulliPoissonKernel (crossoverSingletonProbability μ)
    (measurable_crossoverSingletonProbability μ) (crossoverSingletonLocationKernel μ)
    (fun i ↦ {unitCountVector i})

instance (μ : Kernel Ω (I → ℕ)) [IsMarkovKernel μ] :
    IsMarkovKernel (crossoverSingletonPoissonKernel μ) :=
  isMarkovKernel_crossoverLocatedBernoulliPoissonKernel _ _ _ (fun _ ↦ measurableSet_singleton _)

theorem crossoverSingletonPoissonKernel_spec
    (μ : Kernel Ω (I → ℕ)) [IsMarkovKernel μ] (x : Ω) :
    let γ := crossoverSingletonPoissonKernel μ x
    γ.map Prod.fst = (μ x).map truncateCountVector ∧
    γ.map Prod.snd = poissonCountVectorLaw (fun i ↦ (μ x {unitCountVector i}).toNNReal) ∧
    Integrable (fun v ↦ crossoverCountVectorCost v.1 v.2) γ ∧
    (∫ v,crossoverCountVectorCost v.1 v.2 ∂γ)≤((crossoverSingletonProbability μ x:unitInterval):ℝ)^2 := by
  dsimp only [crossoverSingletonPoissonKernel]
  rw [crossoverLocatedBernoulliPoissonKernel_apply _ _ _ (fun _ ↦ measurableSet_singleton _)]
  obtain ⟨h₁,h₂,hI,hC⟩ := crossoverLocatedBernoulliPoissonCountCoupling_spec
    (crossoverSingletonProbability μ x) (crossoverSingletonLocationKernel μ x)
    (fun _ ↦ measurableSet_singleton _) disjoint_unitCountVector_cells
  rw [crossoverLocatedBernoulliCountLaw_eq_truncate] at h₁
  rw [poissonIIDCountVectorLaw_eq_product _ _ (fun _ ↦ measurableSet_singleton _)
    disjoint_unitCountVector_cells] at h₂
  simpa only [crossoverSingletonLocationKernel_rate,poissonCountVectorLaw] using And.intro h₁ (And.intro h₂ ⟨hI,hC⟩)

end NHBandPoisson
