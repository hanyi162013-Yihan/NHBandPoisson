module

public import NHBandPoisson.RevisedCoreInterior

/-! Refreshing an entire block of rows from a second independent sample preserves
both the periodic and the open Gaussian laws. Operators using only exterior
rows stay fixed under the same refresh. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n L : ℕ}

def directionRefresh (a : Fin L) (p : BandMatrix W L × BandMatrix W L) : BandMatrix W L :=
  fun i j ↦ if i.1 = a then p.2 i j else p.1 i j

theorem measurable_directionRefresh (a : Fin L) :
    Measurable (directionRefresh (W := W) a) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  by_cases h : i.1 = a <;> simp only [directionRefresh, h, ite_true, ite_false] <;> fun_prop

theorem RevisedCoreUsesRows.refresh {E : Type*} {a : Fin L} {A : BandMatrix W L → E}
    (ha : RevisedCoreUsesRows {a}ᶜ A) (X Y : BandMatrix W L) :
    A (directionRefresh a (X,Y)) = A X := by
  apply ha
  intro i hi j
  simp [directionRefresh,show i.1 ≠ a from hi]

theorem directionRefresh_pi {J : Type*} [Fintype J] (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (P : J → Prop) [DecidablePred P] :
    let ρ := Measure.pi (fun _ : J ↦ μ)
    MeasurePreserving (fun p : (J → ℂ) × (J → ℂ) ↦ fun j ↦
      if P j then p.2 j else p.1 j) (ρ.prod ρ) ρ := by
  let F (j : J) (p : ℂ × ℂ) := if P j then p.2 else p.1
  have hf (j : J) : MeasurePreserving (F j) (μ.prod μ) μ := by
    by_cases h : P j
    · simpa only [F,h,ite_true] using (measurePreserving_snd :
        MeasurePreserving Prod.snd (μ.prod μ) μ)
    · simpa only [F,h,ite_false] using (measurePreserving_fst :
        MeasurePreserving Prod.fst (μ.prod μ) μ)
  have he := measurePreserving_arrowProdEquivProdArrow ℂ ℂ J (fun _ ↦ μ) (fun _ ↦ μ)
  exact (measurePreserving_pi _ _ hf).comp (he.symm _)

private theorem directionRefresh_map {J : Type*} [Fintype J] (a : Fin L) (μ : Measure ℂ)
    [IsProbabilityMeasure μ] (P : J → Prop) [DecidablePred P]
    (f : (J → ℂ) → BandMatrix W L) (hf : Measurable f)
    (h : ∀ X Y : J → ℂ, directionRefresh a (f X,f Y) =
      f (fun j ↦ if P j then Y j else X j)) :
    let ρ := (Measure.pi (fun _ : J ↦ μ)).map f
    MeasurePreserving (directionRefresh a) (ρ.prod ρ) ρ := by
  let ν := Measure.pi (fun _ : J ↦ μ)
  have H : MeasurePreserving f ν (ν.map f) := ⟨hf,rfl⟩
  refine ⟨measurable_directionRefresh _,?_⟩
  change ((ν.map f).prod (ν.map f)).map _ = ν.map f
  rw [← (H.prod H).map_eq,Measure.map_map (measurable_directionRefresh _) (H.prod H).measurable]
  have he : directionRefresh a ∘ Prod.map f f =
      f ∘ (fun p : (J → ℂ) × (J → ℂ) ↦ fun j ↦ if P j then p.2 j else p.1 j) :=
    funext fun p ↦ h p.1 p.2
  rw [he]
  exact (H.comp (directionRefresh_pi μ P)).map_eq

theorem directionRefresh_matrixLaw (a : Fin L) :
    let μ := matrixLaw W L
    MeasurePreserving (directionRefresh a) (μ.prod μ) μ := by
  apply directionRefresh_map a (entryLaw W) (fun j : DirectedEntry W L ↦ j.val.1.1 = a)
    assemble (continuous_assemble W L).measurable
  intro X Y
  ext i j
  by_cases h : Adjacent i.1 j.1 <;> simp [directionRefresh,assemble,h]

theorem directionRefresh_openMatrixLaw (a : Fin L) :
    let μ := openMatrixLaw W L
    MeasurePreserving (directionRefresh a) (μ.prod μ) μ := by
  apply directionRefresh_map a (entryLaw W) (fun j : OpenDirectedEntry W L ↦ j.val.1.1 = a)
    assembleOpen (continuous_assembleOpen W L).measurable
  intro X Y
  ext i j
  by_cases h : OpenAdjacent i.1 j.1 <;> simp [directionRefresh,assembleOpen,h]

end NHBandPoisson

