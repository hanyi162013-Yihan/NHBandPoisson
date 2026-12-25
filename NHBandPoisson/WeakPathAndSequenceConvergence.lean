module

public import NHBandPoisson.ProductWeakConvergence
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! Joint convergence with each finite prefix implies joint convergence
with the whole sequence in its product topology. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

def pathAndSequencePrefix {X Y : Type*} (d : ℕ) (p : X × (ℕ → Y)) : X × (Fin d → Y) :=
  (p.1, fun j ↦ p.2 j)

theorem continuous_pathAndSequencePrefix {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (d : ℕ) : Continuous (pathAndSequencePrefix (X := X) (Y := Y) d) :=
  continuous_fst.prodMk (continuous_pi fun j ↦ (continuous_apply (j : ℕ)).comp continuous_snd)

theorem probabilityMeasure_map_continuous_comp {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [BorelSpace X] [BorelSpace Y] [BorelSpace Z]
    (μ : ProbabilityMeasure X) {f : X → Y} {g : Y → Z} (hf : Continuous f) (hg : Continuous g) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.map_map hg.measurable hf.measurable

universe u

theorem tendsto_of_pathAndSequencePrefix_tendsto {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [PolishSpace X] [PolishSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {μ : ProbabilityMeasure (X × (ℕ → Y))} {μs : ℕ → ProbabilityMeasure (X × (ℕ → Y))}
    (h : ∀ d, Tendsto (fun n ↦ (μs n).map (pathAndSequencePrefix d)) atTop
      (𝓝 (μ.map (pathAndSequencePrefix d)))) :
    Tendsto μs atTop (𝓝 μ) := by
  classical
  let Z : Unit ⊕ ℕ → Type _ := Sum.elim (fun _ ↦ X) (fun _ ↦ Y)
  let : ∀ i, TopologicalSpace (Z i) := fun i ↦ by
    cases i <;> dsimp [Z] <;> infer_instance
  let : ∀ i, MeasurableSpace (Z i) := fun i ↦ by
    cases i <;> dsimp [Z] <;> infer_instance
  let : ∀ i, PolishSpace (Z i) := fun i ↦ by cases i <;> assumption
  let : ∀ i, BorelSpace (Z i) := fun i ↦ by cases i <;> assumption
  let e : ((i : Unit ⊕ ℕ) → Z i) ≃ₜ X × (ℕ → Y) :=
    (Homeomorph.sumPiEquivProdPi Unit ℕ Z).trans
      ((Homeomorph.piUnique (fun _ : Unit ↦ X)).prodCongr (Homeomorph.refl _))
  have hμ : (μ.map e.symm : Measure ((i : Unit ⊕ ℕ) → Z i)).InnerRegularWRT IsCompact IsOpen := by
    intro U hU a ha
    obtain ⟨K, hKU, hK, haK⟩ :=
      innerRegular_isCompact_isClosed_measurableSet_of_finite _ hU.measurableSet a ha
    exact ⟨K, hKU, hK.1, haK⟩
  have hFin : ∀ s : Finset (Unit ⊕ ℕ),
      Tendsto (fun n ↦ ((μs n).map e.symm).map s.restrict) atTop
        (𝓝 ((μ.map e.symm).map s.restrict)) := by
    intro s
    let d := s.sup (Sum.elim (fun _ ↦ 0) (fun j ↦ j + 1))
    let G (p : X × (Fin d → Y)) (i : s) : Z i.val :=
      match hi : i.val with
      | .inl _ => p.1
      | .inr j => p.2 ⟨j, by
          have hd := Finset.le_sup (f := Sum.elim (fun _ ↦ 0) (fun j ↦ j + 1)) i.property
          rw [hi] at hd
          exact hd⟩
    have hG : Continuous G := by
      apply continuous_pi
      rintro ⟨i, hi⟩
      cases i with
      | inl i => exact continuous_fst
      | inr j => exact (continuous_apply _).comp continuous_snd
    have he : G ∘ pathAndSequencePrefix (X := X) (Y := Y) d = s.restrict ∘ e.symm := by
      funext p i
      obtain ⟨i, hi⟩ := i
      cases i <;> rfl
    have hD := (ProbabilityMeasure.continuous_map hG).continuousAt.tendsto.comp (h d)
    change Tendsto (fun n ↦ ((μs n).map (pathAndSequencePrefix d)).map G) atTop
      (𝓝 ((μ.map (pathAndSequencePrefix d)).map G)) at hD
    simp_rw [probabilityMeasure_map_continuous_comp _
      (continuous_pathAndSequencePrefix d) hG, he] at hD
    simpa only [probabilityMeasure_map_continuous_comp _ e.symm.continuous s.continuous_restrict] using hD
  have hJ := tendsto_of_finsetRestriction_tendsto hμ hFin
  have hE := (ProbabilityMeasure.continuous_map e.continuous).continuousAt.tendsto.comp hJ
  change Tendsto (fun n ↦ ((μs n).map e.symm).map e) atTop (𝓝 ((μ.map e.symm).map e)) at hE
  simp_rw [probabilityMeasure_map_continuous_comp _ e.symm.continuous e.continuous,
    e.self_comp_symm] at hE
  have hId (P : ProbabilityMeasure (X × (ℕ → Y))) : P.map id = P :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  simpa only [hId] using hE

end NHBandPoisson
