module

public import NHBandPoisson.GaussianRowArrayTranspose
public import NHBandPoisson.SharedBlockComplexGram
public import NHBandPoisson.PeriodicFamilyAnchorLaw

/-! Independent rectangular Gaussian arrays over blocks can be regrouped
as independent rows across the combined block and column index. -/

@[expose] public section

noncomputable section

open Function MeasureTheory
open scoped Matrix

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {R : Type*} [Fintype R] {n L : ℕ}

def gaussianBlockRowArrayLaw (R : Type*) [Fintype R] (n L : ℕ) :
    Measure (Fin L → Matrix R (Fin (n + 2)) ℂ) :=
  Measure.pi (fun _ : Fin L ↦ circularGaussianRowArrayLaw R (Fin (n + 2)) (1 / 2))

instance : IsProbabilityMeasure (gaussianBlockRowArrayLaw R n L) := by
  unfold gaussianBlockRowArrayLaw
  infer_instance

def flattenGaussianBlockRowArray (z : Fin L → Matrix R (Fin (n + 2)) ℂ) :
    Matrix R (Fin L × Fin (n + 2)) ℂ :=
  fun r ↦ flattenGaussianBlockArray (fun b ↦ z b r)

theorem measurePreserving_flattenGaussianBlockRowArray (n L : ℕ) :
    MeasurePreserving (flattenGaussianBlockRowArray (R := R) (n := n) (L := L))
      (gaussianBlockRowArrayLaw R n L) (circularGaussianRowArrayLaw R (Fin L × Fin (n + 2)) (1 / 2)) := by
  let γ := Measure.pi (fun _ : Fin (n + 2) ↦ circularGaussian (1 / 2))
  let e := (Equiv.sigmaEquivProd (Fin L) R).symm
  let d := (Equiv.sigmaEquivProd R (Fin L)).symm
  let E := entryGroupsMeasurableEquiv (X := Fin (n + 2) → ℂ) e
  let D := entryGroupsMeasurableEquiv (X := Fin (n + 2) → ℂ) d
  let S := MeasurableEquiv.piCongrLeft (fun _ : R × Fin L ↦ Fin (n + 2) → ℂ) (Equiv.prodComm (Fin L) R)
  have hE := measurePreserving_entryGroups e γ
  have hD := measurePreserving_entryGroups d γ
  have hS := measurePreserving_piCongrLeft (fun _ : R × Fin L ↦ γ) (Equiv.prodComm (Fin L) R)
  have hSwap := (hD.comp hS).comp (hE.symm E)
  have hFlat := measurePreserving_pi _ _ fun _ : R ↦ measurePreserving_flattenGaussianBlockArray n L
  exact hFlat.comp (show MeasurePreserving (D ∘ S ∘ E.symm) _ _ from hSwap)

theorem measurePreserving_eval_selectedGaussianBlockRowArray
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {b : Ω → Fin L} (hb : Measurable b) :
    MeasurePreserving (fun p : Ω × (Fin L → Matrix R (Fin (n + 2)) ℂ) ↦ p.2 (b p.1))
      (μ.prod (gaussianBlockRowArrayLaw R n L)) (circularGaussianRowArrayLaw R (Fin (n + 2)) (1 / 2)) := by
  let C := Matrix R (Fin (n + 2)) ℂ
  let ν := gaussianBlockRowArrayLaw R n L
  let γ := circularGaussianRowArrayLaw R (Fin (n + 2)) (1 / 2)
  let F (p : Ω × (Fin L → C)) := p.2 (b p.1)
  have hF : Measurable F := measurable_selectedReadout
    (f := fun j (p : Ω × (Fin L → C)) ↦ p.2 j) (hb.comp measurable_fst)
    (fun j ↦ (measurable_pi_apply j).comp measurable_snd)
  refine ⟨hF, ?_⟩
  ext S hS
  rw [Measure.map_apply hF hS, Measure.prod_apply (hF hS)]
  have hFibre (x : Ω) : ν (Prod.mk x ⁻¹' (F ⁻¹' S)) = γ S :=
    (measurePreserving_eval (fun _ : Fin L ↦ γ) (b x)).measure_preimage hS.nullMeasurableSet
  change (∫⁻ x, ν (Prod.mk x ⁻¹' (F ⁻¹' S)) ∂μ) = γ S
  rw [show (fun x ↦ ν (Prod.mk x ⁻¹' (F ⁻¹' S))) = fun _ ↦ γ S from funext hFibre,
    lintegral_const, measure_univ, mul_one]

end NHBandPoisson
