module

public import NHBandPoisson.CrossoverCountVectorTransport

/-! Compose couplings across a common law and retain the sum of their
expected count discrepancies. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

theorem exists_crossoverCountTransport_glue {μ ν ρ : Measure (I → ℕ)} [IsProbabilityMeasure ν]
    {A B : Measure ((I → ℕ) × (I → ℕ))}
    (hA₁ : A.map Prod.fst=μ) (hA₂ : A.map Prod.snd=ν)
    (hB₁ : B.map Prod.fst=ν) (hB₂ : B.map Prod.snd=ρ) :
    ∃ Γ : Measure ((I → ℕ) × (I → ℕ)), Γ.map Prod.fst=μ ∧ Γ.map Prod.snd=ρ ∧
      (∫⁻ p,crossoverCountTransportCost p ∂Γ)≤
        (∫⁻ p,crossoverCountTransportCost p ∂A)+(∫⁻ p,crossoverCountTransportCost p ∂B) := by
  let V := I → ℕ
  let C (b : Bool) : Measure (V × V) := if b then B else A.map Prod.swap
  have hC (b : Bool) : (C b).map Prod.fst=ν := by
    cases b
    · change (A.map Prod.swap).map Prod.fst=ν
      rw [Measure.map_map measurable_fst measurable_swap]
      exact hA₂
    · exact hB₁
  have (b : Bool) : IsProbabilityMeasure (C b) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
      (by rw [hC]; infer_instance)
  obtain ⟨P,_,hPairs⟩ := exists_jointLaw_of_common_firstMarginal ν C hC
  let L (a : V × (Bool → V)) := (a.2 false,a.1)
  let R (a : V × (Bool → V)) := (a.1,a.2 true)
  let F (a : V × (Bool → V)) := (a.2 false,a.2 true)
  have hL : Measurable L := Measurable.of_discrete
  have hR : Measurable R := Measurable.of_discrete
  have hF : Measurable F := Measurable.of_discrete
  have hLeft : P.map L=A := by
    change P.map (Prod.swap ∘ (fun a : V × (Bool → V) ↦ (a.1,a.2 false)))=A
    rw [← Measure.map_map measurable_swap Measurable.of_discrete,hPairs false]
    change (A.map Prod.swap).map Prod.swap=A
    rw [Measure.map_map measurable_swap measurable_swap]
    exact Measure.map_id
  have hRight : P.map R=B := hPairs true
  refine ⟨P.map F,?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst hF]
    change P.map (Prod.fst ∘ L)=μ
    rw [← Measure.map_map measurable_fst hL,hLeft,hA₁]
  · rw [Measure.map_map measurable_snd hF]
    change P.map (Prod.snd ∘ R)=ρ
    rw [← Measure.map_map measurable_snd hR,hRight,hB₂]
  rw [lintegral_map measurable_crossoverCountTransportCost hF]
  calc
    _ ≤ ∫⁻ a,crossoverCountTransportCost (L a)+crossoverCountTransportCost (R a) ∂P := by
      apply lintegral_mono
      intro a
      change ENNReal.ofReal (crossoverCountVectorCost (a.2 false) (a.2 true)) ≤
        ENNReal.ofReal (crossoverCountVectorCost (a.2 false) a.1) +
          ENNReal.ofReal (crossoverCountVectorCost a.1 (a.2 true))
      rw [← ENNReal.ofReal_add (crossoverCountVectorCost_nonneg _ _) (crossoverCountVectorCost_nonneg _ _)]
      exact ENNReal.ofReal_le_ofReal (crossoverCountVectorCost_triangle _ _ _)
    _ = _ := by
      have hCL : Measurable (fun a ↦ crossoverCountTransportCost (L a)) :=
        measurable_crossoverCountTransportCost.comp hL
      rw [lintegral_add_left hCL,
        ← lintegral_map measurable_crossoverCountTransportCost hL,
        ← lintegral_map measurable_crossoverCountTransportCost hR,hLeft,hRight]

end NHBandPoisson
