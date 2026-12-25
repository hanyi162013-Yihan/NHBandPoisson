module

public import NHBandPoisson.Model
public import Mathlib.Probability.Independence.Basic

/-! The ordinary open chain and its coupling to the periodic box. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- Blocks adjacent in the ordinary path, including each diagonal block. -/
def OpenAdjacent {ℓ : ℕ} (b c : Fin ℓ) : Prop :=
  b = c ∨ b.val + 1 = c.val ∨ c.val + 1 = b.val

instance {ℓ : ℕ} (b c : Fin ℓ) : Decidable (OpenAdjacent b c) := by
  unfold OpenAdjacent
  infer_instance

theorem openAdjacent_adjacent {b c : Fin ℓ} (h : OpenAdjacent b c) : Adjacent b c := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (by rw [h, Nat.mod_eq_of_lt c.isLt]))
  · exact Or.inr (Or.inr (by rw [h, Nat.mod_eq_of_lt b.isLt]))

abbrev OpenDirectedEntry (W ℓ : ℕ) :=
  {p : Site W ℓ × Site W ℓ // OpenAdjacent p.1.1 p.2.1}

def openEntryEmbedding (W ℓ : ℕ) : OpenDirectedEntry W ℓ ↪ DirectedEntry W ℓ where
  toFun p := ⟨p.val, openAdjacent_adjacent p.property⟩
  inj' := fun _ _ h ↦ Subtype.ext (congrArg (fun p : DirectedEntry W ℓ ↦ p.val) h)

/-- Independently sample the entries of all directed path bonds and diagonal blocks. -/
noncomputable def openSampleLaw (W ℓ : ℕ) : Measure (OpenDirectedEntry W ℓ → ℂ) :=
  Measure.pi fun _ ↦ entryLaw W

instance (W ℓ : ℕ) : IsProbabilityMeasure (openSampleLaw W ℓ) := by
  unfold openSampleLaw
  infer_instance

def assembleOpen (x : OpenDirectedEntry W ℓ → ℂ) : BandMatrix W ℓ :=
  fun i j ↦ if h : OpenAdjacent i.1 j.1 then x ⟨(i,j),h⟩ else 0

theorem continuous_assembleOpen (W ℓ : ℕ) : Continuous (assembleOpen (W := W) (ℓ := ℓ)) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  by_cases h : OpenAdjacent i.1 j.1
  · simpa [assembleOpen, h] using continuous_apply (⟨(i,j),h⟩ : OpenDirectedEntry W ℓ)
  · simpa [assembleOpen, h] using (continuous_const (y := (0 : ℂ)))

theorem measurableEmbedding_assembleOpen (W ℓ : ℕ) :
    MeasurableEmbedding (assembleOpen (W := W) (ℓ := ℓ)) := by
  apply (continuous_assembleOpen W ℓ).measurableEmbedding
  intro x y h
  funext p
  simpa [assembleOpen, p.property] using congrArg (fun A : BandMatrix W ℓ ↦ A p.val.1 p.val.2) h

/-- The law of the ordinary open box in Section 3. -/
noncomputable def openMatrixLaw (W ℓ : ℕ) : Measure (BandMatrix W ℓ) :=
  (openSampleLaw W ℓ).map assembleOpen

instance (W ℓ : ℕ) : IsProbabilityMeasure (openMatrixLaw W ℓ) := by
  unfold openMatrixLaw
  infer_instance

/-- Keep the ordinary path bonds in a sample from the periodic ensemble. -/
def cutPeriodicWrap (A : BandMatrix W ℓ) : BandMatrix W ℓ :=
  fun i j ↦ if OpenAdjacent i.1 j.1 then A i j else 0

theorem continuous_cutPeriodicWrap (W ℓ : ℕ) : Continuous (cutPeriodicWrap (W := W) (ℓ := ℓ)) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  by_cases h : OpenAdjacent i.1 j.1
  · simpa [cutPeriodicWrap, h] using (continuous_id.matrix_elem i j :
      Continuous (fun A : BandMatrix W ℓ ↦ A i j))
  · simpa [cutPeriodicWrap, h] using (continuous_const (y := (0 : ℂ)))

/-- Restrict an i.i.d. product to an injectively chosen set of coordinates. -/
theorem pi_const_map_embedding {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] (e : κ ↪ ι) :
    (Measure.pi (fun _ : ι ↦ μ)).map (fun x i ↦ x (e i)) = Measure.pi (fun _ : κ ↦ μ) := by
  have hI : iIndepFun (fun (i : ι) (x : ι → E) ↦ x i) (Measure.pi (fun _ : ι ↦ μ)) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have h := (hI.precomp e.injective).map_fun_eq_pi_map fun i ↦ (measurable_pi_apply (e i)).aemeasurable
  change (Measure.pi (fun _ : ι ↦ μ)).map (fun x i ↦ x (e i)) =
    Measure.pi (fun _ : κ ↦ μ)
  rw [h]
  congr 1
  funext i
  exact (measurePreserving_eval (μ := fun _ : ι ↦ μ) (e i)).map_eq

/-- Deleting the wraparound bonds gives exactly the open-box law. -/
theorem matrixLaw_map_cutPeriodicWrap (W ℓ : ℕ) :
    (matrixLaw W ℓ).map cutPeriodicWrap = openMatrixLaw W ℓ := by
  let e := openEntryEmbedding W ℓ
  let f (x : DirectedEntry W ℓ → ℂ) : OpenDirectedEntry W ℓ → ℂ := fun p ↦ x (e p)
  have hf : Measurable f := Measurable.of_eval fun p ↦ measurable_pi_apply (e p)
  have hcomm : (cutPeriodicWrap (W := W) (ℓ := ℓ)) ∘ assemble = assembleOpen ∘ f := by
    funext x i j
    by_cases h : OpenAdjacent i.1 j.1
    · simp [cutPeriodicWrap, assemble, assembleOpen, h, openAdjacent_adjacent h, f, e, openEntryEmbedding]
      rfl
    · simp [cutPeriodicWrap, assembleOpen, h]
  rw [matrixLaw, openMatrixLaw, Measure.map_map (continuous_cutPeriodicWrap W ℓ).measurable
    (continuous_assemble W ℓ).measurable, hcomm,
    ← Measure.map_map (continuous_assembleOpen W ℓ).measurable hf]
  congr 1
  exact pi_const_map_embedding (entryLaw W) e

end NHBandPoisson
