module

public import NHBandPoisson.IndependentPoissonRestrictionCoupling

/-! Two disjoint planar windows can be represented on a coupling by
a pair of independent finite configurations. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson.PlanarPoissonSample

open FinitePlanarPoisson (stateLaw boundedWindow_volume_lt_top)

theorem exists_twoPoissonRestrictionCoupling {E A : Set ℂ}
    (hE : MeasurableSet E) (hA : MeasurableSet A)
    (hEb : Bornology.IsBounded E) (hAb : Bornology.IsBounded A) (hDis : Disjoint E A) :
    ∃ P : Measure (State × (FinitePlanarPoisson.State × FinitePlanarPoisson.State)),
      P.map Prod.fst = law ∧
      P.map Prod.snd = (stateLaw (volume.restrict E)).prod (stateLaw (volume.restrict A)) ∧
      ∀ᵐ p ∂P, (FinitePlanarPoisson.configuration p.2.1).measure = (atoms p.1).restrict E ∧
        (FinitePlanarPoisson.configuration p.2.2).measure = (atoms p.1).restrict A := by
  let D : Fin 2 → Set ℂ := ![E,A]
  have hD (i : Fin 2) : MeasurableSet (D i) := by
    fin_cases i
    · exact hE
    · exact hA
  have hDb (i : Fin 2) : Bornology.IsBounded (D i) := by
    fin_cases i
    · exact hEb
    · exact hAb
  have hDArea (i j : Fin 2) (hij : i ≠ j) : volume (D i ∩ D j) = 0 := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hDis.inter_eq ▸ measure_empty
    · exact hDis.symm.inter_eq ▸ measure_empty
    · exact (hij rfl).elim
  let ν (i : Fin 2) := stateLaw (volume.restrict (D i))
  have (i : Fin 2) : IsFiniteMeasure ((volume : Measure ℂ).restrict (D i)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact boundedWindow_volume_lt_top (hDb i)
  obtain ⟨P,hP,hQ,hConfig⟩ := exists_independentPoissonRestrictionCoupling D hD hDb hDArea
  let e : (Fin 2 → FinitePlanarPoisson.State) ≃ᵐ
      FinitePlanarPoisson.State × FinitePlanarPoisson.State := MeasurableEquiv.finTwoArrow
  let f : State × (Fin 2 → FinitePlanarPoisson.State) ≃ᵐ
      State × (FinitePlanarPoisson.State × FinitePlanarPoisson.State) :=
    (MeasurableEquiv.refl State).prodCongr e
  have hf : Measurable f := f.measurable
  have hPres : MeasurePreserving e (Measure.pi ν) ((ν 0).prod (ν 1)) := measurePreserving_piFinTwo ν
  refine ⟨P.map f,?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst hf]
    exact hP
  · rw [Measure.map_map measurable_snd hf]
    change P.map (e ∘ Prod.snd) = _
    rw [← Measure.map_map e.measurable measurable_snd,hQ,hPres.map_eq]
    rfl
  · apply f.measurableEmbedding.ae_map_iff.mpr
    filter_upwards [hConfig] with p hp
    exact ⟨hp 0,hp 1⟩

end NHBandPoisson.PlanarPoissonSample
