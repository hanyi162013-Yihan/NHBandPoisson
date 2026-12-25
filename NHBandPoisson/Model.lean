module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! The periodic complex Gaussian ensemble of Section 1.1. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

namespace NHBandPoisson

/-- A site is indexed by its cyclic block and its position in that block. -/
abbrev Site (W ℓ : ℕ) := Fin ℓ × Fin W

abbrev BandMatrix (W ℓ : ℕ) := Matrix (Site W ℓ) (Site W ℓ) ℂ
abbrev BandVector (W ℓ : ℕ) := Site W ℓ → ℂ

/-- The diagonal and the two cyclic nearest-neighbor bonds. -/
def Adjacent {ℓ : ℕ} (b c : Fin ℓ) : Prop :=
  b = c ∨ (b.val + 1) % ℓ = c.val ∨ (c.val + 1) % ℓ = b.val

instance {ℓ : ℕ} (b c : Fin ℓ) : Decidable (Adjacent b c) := by
  unfold Adjacent
  infer_instance

theorem adjacent_symm {ℓ : ℕ} {b c : Fin ℓ} (h : Adjacent b c) : Adjacent c b := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

/-- The index of a sampled entry is an ordered pair of sites in the band. -/
abbrev DirectedEntry (W ℓ : ℕ) :=
  {p : Site W ℓ × Site W ℓ // Adjacent p.1.1 p.2.1}

def reverseEntry (W ℓ : ℕ) : DirectedEntry W ℓ ≃ DirectedEntry W ℓ where
  toFun p := ⟨(p.val.2, p.val.1), adjacent_symm p.property⟩
  invFun p := ⟨(p.val.2, p.val.1), adjacent_symm p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The real and imaginary parts each have variance 1 / (6W). -/
noncomputable def entryLaw (W : ℕ) : Measure ℂ :=
  let g := gaussianReal 0 ((6 * (W : ℝ≥0))⁻¹)
  (g.prod g).map Complex.equivRealProdCLM.symm

instance (W : ℕ) : IsProbabilityMeasure (entryLaw W) := by
  unfold entryLaw
  infer_instance

/-- Independent samples on all directed supported entries. -/
noncomputable def sampleLaw (W ℓ : ℕ) : Measure (DirectedEntry W ℓ → ℂ) :=
  Measure.pi (fun _ ↦ entryLaw W)

instance (W ℓ : ℕ) : IsProbabilityMeasure (sampleLaw W ℓ) := by
  unfold sampleLaw
  infer_instance

/-- Insert the samples in the band and fill the other entries with zero. -/
def assemble {W ℓ : ℕ} (x : DirectedEntry W ℓ → ℂ) : BandMatrix W ℓ :=
  fun i j ↦ if h : Adjacent i.1 j.1 then x ⟨(i, j), h⟩ else 0

theorem continuous_assemble (W ℓ : ℕ) :
    Continuous (assemble (W := W) (ℓ := ℓ)) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  by_cases h : Adjacent i.1 j.1
  · simpa [assemble, h] using
      (continuous_apply (⟨(i, j), h⟩ : DirectedEntry W ℓ))
  · simpa only [assemble, dite_eq_right h] using (continuous_const (y := (0 : ℂ)))

theorem assemble_zero_off_band {W ℓ : ℕ} (x : DirectedEntry W ℓ → ℂ)
    {i j : Site W ℓ} (h : ¬ Adjacent i.1 j.1) : assemble x i j = 0 := by
  simp [assemble, h]

noncomputable def matrixLaw (W ℓ : ℕ) : Measure (BandMatrix W ℓ) :=
  (sampleLaw W ℓ).map assemble

instance (W ℓ : ℕ) : IsProbabilityMeasure (matrixLaw W ℓ) := by
  unfold matrixLaw
  infer_instance

/-- Each supported matrix entry has the specified complex Gaussian marginal. -/
theorem matrixLaw_map_entry {W ℓ : ℕ} {i j : Site W ℓ} (h : Adjacent i.1 j.1) :
    (matrixLaw W ℓ).map (fun A ↦ A i j) = entryLaw W := by
  let p : DirectedEntry W ℓ := ⟨(i, j), h⟩
  have hm : Measurable (fun A : BandMatrix W ℓ ↦ A i j) :=
    Matrix.measurable_apply
  have heval : (fun A : BandMatrix W ℓ ↦ A i j) ∘ assemble = Function.eval p := by
    funext x
    simp [assemble, Function.comp_apply, Function.eval, h, p]
  rw [matrixLaw, Measure.map_map hm (continuous_assemble W ℓ).measurable, heval]
  exact (measurePreserving_eval (μ := fun _ : DirectedEntry W ℓ ↦ entryLaw W) p).map_eq

/-- Conjugation fixes the one-entry law. -/
theorem entryLaw_map_conj (W : ℕ) :
    (entryLaw W).map Complex.conjCLE = entryLaw W := by
  let g := gaussianReal 0 ((6 * (W : ℝ≥0))⁻¹)
  let e : ℝ × ℝ → ℂ := Complex.equivRealProdCLM.symm
  let f : ℝ × ℝ → ℝ × ℝ := Prod.map id Neg.neg
  have he : Measurable e := Complex.equivRealProdCLM.symm.continuous.measurable
  have hf : Measurable f := measurable_id.prodMap measurable_neg
  have hg : g.map (fun y ↦ -y) = g := by simp [g, gaussianReal_map_neg]
  have hcomm : (⇑Complex.conjCLE ∘ e) = e ∘ f := by
    funext p
    apply Complex.ext <;> rfl
  change ((g.prod g).map e).map Complex.conjCLE = (g.prod g).map e
  rw [Measure.map_map Complex.conjCLE.continuous.measurable he, hcomm,
    ← Measure.map_map he hf]
  congr 1
  change (g.prod g).map (Prod.map id Neg.neg) = g.prod g
  rw [← Measure.map_prod_map g g measurable_id measurable_neg, Measure.map_id, hg]

theorem continuous_adjoint (W ℓ : ℕ) :
    Continuous (Matrix.conjTranspose : BandMatrix W ℓ → BandMatrix W ℓ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  exact Complex.conjCLE.continuous.comp ((continuous_apply i).comp (continuous_apply j))

/-- Reversing all directed bonds and conjugating their values preserves the ensemble. -/
theorem matrixLaw_map_adjoint (W ℓ : ℕ) :
    (matrixLaw W ℓ).map Matrix.conjTranspose = matrixLaw W ℓ := by
  let reorder : (DirectedEntry W ℓ → ℂ) ≃ᵐ (DirectedEntry W ℓ → ℂ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) (reverseEntry W ℓ).symm
  let conjugate : (DirectedEntry W ℓ → ℂ) → (DirectedEntry W ℓ → ℂ) :=
    fun x p ↦ Complex.conjCLE (x p)
  have hreorder : (sampleLaw W ℓ).map reorder = sampleLaw W ℓ := by
    exact (measurePreserving_piCongrLeft (fun _ : DirectedEntry W ℓ ↦ entryLaw W)
      (reverseEntry W ℓ).symm).map_eq
  have hconj : Measurable conjugate :=
    Measurable.of_eval fun p ↦
      Complex.conjCLE.continuous.measurable.comp (measurable_pi_apply p)
  have hconjLaw : (sampleLaw W ℓ).map conjugate = sampleLaw W ℓ := by
    unfold sampleLaw
    rw [Measure.pi_map_pi (f := fun _ ↦ ⇑Complex.conjCLE)
      (fun _ ↦ Complex.conjCLE.continuous.measurable.aemeasurable)]
    simp only [entryLaw_map_conj]
  have hcomm : (Matrix.conjTranspose ∘ (assemble (W := W) (ℓ := ℓ))) =
      assemble ∘ conjugate ∘ reorder := by
    funext x i j
    by_cases h : Adjacent i.1 j.1
    · have h' := adjacent_symm h
      simp only [Function.comp_def, assemble, h, h', dite_eq_left, conjugate,
        Matrix.conjTranspose_apply, Complex.conjCLE_apply]
      rfl
    · have h' : ¬ Adjacent j.1 i.1 := fun hj ↦ h (adjacent_symm hj)
      simp [Function.comp_def, assemble, h, h', Matrix.conjTranspose_apply]
  have hass := (continuous_assemble W ℓ).measurable
  unfold matrixLaw
  rw [Measure.map_map (continuous_adjoint W ℓ).measurable hass, hcomm,
    ← Measure.map_map hass (hconj.comp reorder.measurable),
    ← Measure.map_map hconj reorder.measurable, hreorder, hconjLaw]

end NHBandPoisson
