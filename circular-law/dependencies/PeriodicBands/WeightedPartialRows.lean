module

public import PeriodicBands.RowChoiceSupport
public import PeriodicBands.PartialRowDeterminant

/-! # Weights and invalid matchings in the original determinant expansion -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem supported_row_choice_determinant (K D : Matrix ι ι ℂ) (I : Finset ι) (f : I → ι) :
    rowChoiceDeterminant K D (supportedRowChoice I f) =
      (∏ i : I, K i (f i)) * (partialRowMatrix D I f).det := by
  classical
  let s := fun i : ι => if hi : i ∈ I then K i (f ⟨i, hi⟩) else 1
  have hRows : (fun i => rowChoiceVector K D i (supportedRowChoice I f i)) =
      (fun i => s i • partialRowMatrix D I f i) := by
    funext i
    by_cases hi : i ∈ I
    · ext j
      by_cases hj : j = f ⟨i, hi⟩
      · simp [rowChoiceVector, supportedRowChoice, partialRowMatrix, s, hi, Pi.single_apply, hj]
      · simp [rowChoiceVector, supportedRowChoice, partialRowMatrix, s, hi, Pi.single_apply, hj, Ne.symm hj]
    · simp [rowChoiceVector, supportedRowChoice, partialRowMatrix, s, hi]
  have hWeight : (∏ i, s i) = ∏ i : I, K i (f i) := by
    have h := (Finset.prod_attach_eq_prod_dite I (fun i => K i (f i))).symm
    rw [← Finset.univ_eq_attach I] at h
    exact h
  unfold rowChoiceDeterminant
  rw [hRows]
  have h := (Matrix.detRowAlternating : (ι → ℂ) [⋀^ι]→ₗ[ℂ] ℂ).toMultilinearMap.map_smul_univ
    s (partialRowMatrix D I f)
  change Matrix.det (fun i => s i • partialRowMatrix D I f i) =
    (∏ i, s i) * (partialRowMatrix D I f).det at h
  rw [h, hWeight]

theorem supported_row_choice_zero_of_not_injective (K D : Matrix ι ι ℂ) (I : Finset ι)
    (f : I → ι) (hf : ¬Function.Injective f) :
    rowChoiceDeterminant K D (supportedRowChoice I f) = 0 := by
  rw [supported_row_choice_determinant, partial_row_determinant_zero_of_not_injective D I f hf, mul_zero]

theorem supported_row_choice_norm_sq (K D : Matrix ι ι ℂ) (I : Finset ι) (f : I ↪ ι) :
    ‖rowChoiceDeterminant K D (supportedRowChoice I f)‖ ^ 2 =
      (∏ i : I, ‖K i (f i)‖ ^ 2) * ‖(partialComplementMatrix D I f).det‖ ^ 2 := by
  rw [supported_row_choice_determinant, norm_mul, norm_prod, mul_pow, ← Finset.prod_pow,
    partial_row_determinant_norm]

theorem row_choice_energy_sum_embeddings (K D : Matrix ι ι ℂ) :
    determinantRowChoiceEnergy K D =
      ∑ I : Finset ι, ∑ f : I ↪ ι,
        (∏ i : I, ‖K i (f i)‖ ^ 2) * ‖(partialComplementMatrix D I f).det‖ ^ 2 := by
  classical
  rw [row_choice_energy_sum_support]
  apply Finset.sum_congr rfl
  intro I _
  have h : (∑ f : I → ι, ‖rowChoiceDeterminant K D (supportedRowChoice I f)‖ ^ 2) =
      ∑ f : {f : I → ι // Function.Injective f},
        ‖rowChoiceDeterminant K D (supportedRowChoice I f.val)‖ ^ 2 := by
    have hSub := Finset.sum_subtype (p := fun f : I → ι => Function.Injective f)
      (F := inferInstance)
      (Finset.univ.filter (fun f : I → ι => Function.Injective f)) (by simp)
      (fun f => ‖rowChoiceDeterminant K D (supportedRowChoice I f)‖ ^ 2)
    rw [← hSub]
    apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro f _ hf
    have hNot : ¬Function.Injective f := by simpa using hf
    simp [supported_row_choice_zero_of_not_injective K D I f hNot]
  rw [h]
  let e : {f : I → ι // Function.Injective f} ≃ (I ↪ ι) :=
    { toFun := fun f => ⟨f.val, f.property⟩
      invFun := fun f => ⟨f, f.injective⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply Fintype.sum_equiv e
  intro f
  exact supported_row_choice_norm_sq K D I (e f)

end PeriodicBands
