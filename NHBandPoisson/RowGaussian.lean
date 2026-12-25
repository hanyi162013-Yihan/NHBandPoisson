module

public import NHBandPoisson.CircularGaussian
public import NHBandPoisson.Delocalization

/-! The unconditional Gaussian law of one row evaluated on a fixed vector. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix NNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

abbrev RowSupport (i : Site W ℓ) := {j : Site W ℓ // Adjacent i.1 j.1}

/-- Convert a supported column in a fixed row to a supported matrix entry. -/
def toDirectedEntry {i : Site W ℓ} (j : RowSupport i) : DirectedEntry W ℓ :=
  ⟨(i, j.val), j.property⟩

theorem assemble_mulVec_row_eq_sum (x : DirectedEntry W ℓ → ℂ)
    (v : BandVector W ℓ) (i : Site W ℓ) :
    (assemble x *ᵥ v) i = ∑ j : RowSupport i, v j.val * x (toDirectedEntry j) := by
  classical
  change (∑ j, assemble x i j * v j) = _
  calc
    _ = ∑ j ∈ Finset.univ.filter (fun j ↦ Adjacent i.1 j.1), assemble x i j * v j := by
      symm
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : Adjacent i.1 j.1 <;> simp [assemble, h]
    _ = ∑ j : RowSupport i, assemble x i j.val * v j.val := by
      simpa only [Finset.subtype_univ] using
        (Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
          (p := fun j : Site W ℓ ↦ Adjacent i.1 j.1) (fun j ↦ assemble x i j * v j)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      simp [assemble, j.property, toDirectedEntry, mul_comm]

/-- Half the mean-square modulus of the row action on a fixed vector. -/
noncomputable def rowComponentVariance (i : Site W ℓ) (v : BandVector W ℓ) : ℝ≥0 :=
  (6 * (W : ℝ≥0))⁻¹ * ∑ j : RowSupport i, ‖v j.val‖₊ ^ 2

theorem rowComponentVariance_pos_of_coord_ne_zero (hW : 0 < W)
    (i : Site W ℓ) (v : BandVector W ℓ) (hi : v i ≠ 0) :
    0 < rowComponentVariance i v := by
  let j : RowSupport i := ⟨i, Or.inl rfl⟩
  have hpos : 0 < (‖v j.val‖₊ : ℝ) := norm_pos_iff.mpr hi
  have hj : 0 < ‖v j.val‖₊ ^ 2 := pow_pos (NNReal.coe_pos.mp hpos) _
  unfold rowComponentVariance
  apply mul_pos (by positivity)
  exact hj.trans_le (Finset.single_le_sum (f := fun k : RowSupport i ↦ ‖v k.val‖₊ ^ 2)
    (fun _ _ ↦ zero_le) (Finset.mem_univ j))

private def rowIndexEquiv (W ℓ : ℕ) :
    (Σ i : Site W ℓ, RowSupport i) ≃ DirectedEntry W ℓ where
  toFun p := toDirectedEntry p.2
  invFun p := ⟨p.val.1, ⟨p.val.2, p.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Arrange the independent supported entries first by row, then by column. -/
noncomputable def entriesAsRows (W ℓ : ℕ) : (DirectedEntry W ℓ → ℂ) ≃ᵐ
    ((i : Site W ℓ) → RowSupport i → ℂ) where
  toFun x := fun _ j ↦ x (toDirectedEntry j)
  invFun y := fun p ↦ y p.val.1 ⟨p.val.2, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := Measurable.of_eval fun _ ↦ Measurable.of_eval fun j ↦
    measurable_pi_apply (toDirectedEntry j)
  measurable_invFun := Measurable.of_eval fun p ↦
    (measurable_pi_apply (⟨p.val.2, p.property⟩ : RowSupport p.val.1)).comp (measurable_pi_apply p.val.1)

@[simp] theorem entriesAsRows_apply (x : DirectedEntry W ℓ → ℂ)
    (i : Site W ℓ) (j : RowSupport i) :
    entriesAsRows W ℓ x i j = x (toDirectedEntry j) := rfl

@[simp] theorem entriesAsRows_symm_apply (x : (i : Site W ℓ) → RowSupport i → ℂ)
    (p : DirectedEntry W ℓ) :
    (entriesAsRows W ℓ).symm x p = x p.val.1 ⟨p.val.2, p.property⟩ := rfl

theorem sampleLaw_map_entriesAsRows (W ℓ : ℕ) :
    (sampleLaw W ℓ).map (entriesAsRows W ℓ) =
      Measure.pi (fun _ : Site W ℓ ↦ Measure.pi (fun _ ↦ entryLaw W)) := by
  let e := entriesAsRows W ℓ
  let ν : Measure ((i : Site W ℓ) → RowSupport i → ℂ) :=
    Measure.pi fun _ ↦ Measure.pi fun _ ↦ entryLaw W
  have he : ν.map e.symm = sampleLaw W ℓ := by
    symm
    unfold sampleLaw
    apply Measure.pi_eq
    intro U hU
    have hs : e.symm ⁻¹' Set.univ.pi U =
        Set.univ.pi (fun (i : Site W ℓ) ↦ Set.univ.pi (fun j : RowSupport i ↦ U (toDirectedEntry j))) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro h i j
        have h' := h (toDirectedEntry j)
        simpa only [e, entriesAsRows_symm_apply, toDirectedEntry] using h'
      · intro h p
        have h' := h p.val.1 ⟨p.val.2, p.property⟩
        simpa only [e, entriesAsRows_symm_apply, toDirectedEntry, Subtype.coe_eta, Prod.eta] using h'
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hU), hs]
    unfold ν
    simp only [Measure.pi_pi]
    let f (p : Σ i : Site W ℓ, RowSupport i) := entryLaw W (U (rowIndexEquiv W ℓ p))
    calc
      _ = ∏ p, f p := (Fintype.prod_sigma f).symm
      _ = _ := (rowIndexEquiv W ℓ).prod_comp (fun p ↦ entryLaw W (U p))
  change (sampleLaw W ℓ).map e = ν
  rw [← he, Measure.map_map e.measurable e.symm.measurable]
  have hid : (e : _ → _) ∘ e.symm = id := funext e.apply_symm_apply
  rw [hid, Measure.map_id]

/-- For a fixed vector, all row actions have a product law with the stated
circular Gaussian component variances. -/
theorem matrixLaw_mulVec_map_pi (v : BandVector W ℓ) :
    (matrixLaw W ℓ).map (fun A ↦ A *ᵥ v) =
      Measure.pi (fun i ↦ circularGaussian (rowComponentVariance i v)) := by
  let evaluate (i : Site W ℓ) (y : RowSupport i → ℂ) :=
    ∑ j, v j.val * y j
  have heval (i : Site W ℓ) : Measurable (evaluate i) := by
    unfold evaluate
    fun_prop
  have hrow (i : Site W ℓ) :
      (Measure.pi (fun _ : RowSupport i ↦ entryLaw W)).map (evaluate i) =
        circularGaussian (rowComponentVariance i v) := by
    simp only [entryLaw_eq_circularGaussian, evaluate, circularGaussian_weighted_sum,
      rowComponentVariance, Finset.mul_sum]
  have hcomp :
      (fun A ↦ A *ᵥ v) ∘ assemble =
        (fun y i ↦ evaluate i (y i)) ∘ entriesAsRows W ℓ := by
    funext x i
    rw [Function.comp_apply, assemble_mulVec_row_eq_sum]
    simp [evaluate]
  have hMatrix : Measurable (fun A : BandMatrix W ℓ ↦ A *ᵥ v) :=
    (continuous_id.matrix_mulVec continuous_const).measurable
  have hcombine : Measurable (fun (y : (i : Site W ℓ) → RowSupport i → ℂ) i ↦ evaluate i (y i)) :=
    Measurable.of_eval fun i ↦ (heval i).comp (measurable_pi_apply i)
  rw [matrixLaw, Measure.map_map hMatrix (continuous_assemble W ℓ).measurable, hcomp,
    ← Measure.map_map hcombine (entriesAsRows W ℓ).measurable, sampleLaw_map_entriesAsRows,
    Measure.pi_map_pi (fun i ↦ (heval i).aemeasurable)]
  simp only [hrow]

end NHBandPoisson
