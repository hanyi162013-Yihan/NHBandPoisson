module

public import NHBandPoisson.RevisedCoreGaussianColumns

/-! Rotations act on the end rows separately, while signs act on the
independent columns. Both symmetries descend through matrix inversion. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped Matrix ENNReal NNReal

namespace NHBandPoisson

variable {W : ℕ}
local notation "R" => Site W 2

theorem revisedCore_map_symmetry {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure E} {ν : Measure F} {A : E → F} {g : E → E} {h : F → F}
    (hA : MeasurePreserving A μ ν) (hg : MeasurePreserving g μ μ)
    (hm : Measurable h) (he : ∀ x, A (g x) = h (A x)) : MeasurePreserving h ν ν := by
  refine ⟨hm, ?_⟩
  rw [← hA.map_eq,Measure.map_map hm hA.measurable,
    show h ∘ A = A ∘ g from (funext he).symm,
    ← Measure.map_map hA.measurable hg.measurable,hg.map_eq]

def revisedCoreScaleMatrix (d : Fin 2 → R → ℂ) (Z : BandMatrix W 2) : BandMatrix W 2 :=
  Matrix.of fun i j ↦ d i.1 j * Z i j

theorem revisedCore_scale_preserving (d : Fin 2 → R → ℂ) :
    MeasurePreserving (revisedCoreScaleMatrix d)
      (circularGaussianRowArrayLaw R R (6*(W:ℝ≥0))⁻¹) (revisedCoreGaussianLaw d) := by
  let σ := (6*(W:ℝ≥0))⁻¹
  let μ := Measure.pi (fun _ : R ↦ circularGaussian σ)
  have h (j : R) : MeasurePreserving (revisedCoreScale d j) μ (revisedCoreGaussianColumn d j) := by
    refine ⟨measurable_revisedCoreScale d j,?_⟩
    rw [revisedCoreGaussianColumn,entryLaw_eq_circularGaussian]
  have hp := measurePreserving_pi (fun _ ↦ μ) _ h
  have ht : MeasurePreserving (fun Z : BandMatrix W 2 ↦ Zᵀ)
      (show Measure (BandMatrix W 2) from Measure.pi (revisedCoreGaussianColumn d))
      (revisedCoreGaussianLaw d) := ⟨continuous_id.matrix_transpose.measurable,rfl⟩
  exact ht.comp (hp.comp (measurePreserving_transpose_circularGaussianRowArray (I:=R) (J:=R) σ))

theorem revisedCore_gaussian_rotations (d : Fin 2 → R → ℂ) :
    RevisedCoreEndRotations (revisedCoreInverseLaw (revisedCoreGaussianLaw d)) := by
  intro U
  let D : BandMatrix W 2 := diagonalBlockMatrix (fun _ ↦ U.val)
  have hD : Dᴴ * D = 1 := diagonalBlockMatrix_conjTranspose_mul _
    (fun _ ↦ complexUnitary_conjTranspose_mul U)
  let σ := (6*(W:ℝ≥0))⁻¹
  let μ := Measure.pi (fun _ : R ↦ circularGaussian σ)
  have hf : MeasurePreserving (fun v ↦ Dᴴ *ᵥ v) μ μ :=
    ⟨(continuous_const.matrix_mulVec continuous_id).measurable,
      map_circularGaussian_pi_mulVec σ _ (by rw [Matrix.conjTranspose_conjTranspose,hD])⟩
  have hp : MeasurePreserving (fun Z : BandMatrix W 2 ↦ Dᴴ * Z)
      (circularGaussianRowArrayLaw R R σ) (circularGaussianRowArrayLaw R R σ) := by
    have ht := measurePreserving_transpose_circularGaussianRowArray (I:=R) (J:=R) σ
    exact ht.comp ((measurePreserving_pi (fun _ : R ↦ μ) _ (fun _ ↦ hf)).comp ht)
  have he (Z : BandMatrix W 2) :
      revisedCoreScaleMatrix d (Dᴴ * Z) = Dᴴ * revisedCoreScaleMatrix d Z := by
    ext i j
    simp only [revisedCoreScaleMatrix,Matrix.of_apply,Matrix.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k.1 = i.1
    · rw [h]
      ring
    · simp [D,diagonalBlockMatrix,Matrix.conjTranspose_apply,h]
  have hm := revisedCore_map_symmetry (revisedCore_scale_preserving d) hp
    (show Measurable (fun Z : BandMatrix W 2 ↦ Dᴴ * Z) from
      (continuous_const.matrix_mul continuous_id).measurable) he
  have hi : MeasurePreserving (fun Z : BandMatrix W 2 ↦ Z⁻¹)
      (revisedCoreGaussianLaw d) (revisedCoreInverseLaw (revisedCoreGaussianLaw d)) :=
    ⟨measurable_complexMatrixInverse,rfl⟩
  apply revisedCore_map_symmetry hi hm (continuous_id.matrix_mul continuous_const).measurable
  intro Z
  rw [Matrix.mul_inv_rev, Matrix.inv_eq_right_inv hD]
  rfl

theorem revisedCore_gaussian_signs (d : Fin 2 → R → ℂ) :
    RevisedCoreRowSigns (revisedCoreInverseLaw (revisedCoreGaussianLaw d)) := by
  intro τ
  let D : BandMatrix W 2 := Matrix.diagonal (revisedCoreSign τ)
  have hD : D * D = 1 := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    cases h : τ i <;> simp [revisedCoreSign,h]
  have hT : Dᴴ = D := by
    ext i j
    by_cases h : i = j
    · subst j
      cases ht : τ i <;> simp [D,revisedCoreSign,ht]
    · simp [D,Matrix.conjTranspose_apply,h,Ne.symm h]
  let U : ComplexUnitary R := ⟨D,Matrix.mem_unitaryGroup_iff.mpr (by change D * Dᴴ = 1; rw [hT,hD])⟩
  have hp := measurePreserving_circularGaussianRowArray_mul_unitary
    (I:=R) (6*(W:ℝ≥0))⁻¹ U
  have he (Z : BandMatrix W 2) :
      revisedCoreScaleMatrix d (Z * U.val) = revisedCoreScaleMatrix d Z * D := by
    ext i j
    simp only [U,D,revisedCoreScaleMatrix,Matrix.of_apply,Matrix.mul_diagonal,mul_assoc]
  have hm := revisedCore_map_symmetry (revisedCore_scale_preserving d) hp
    (show Measurable (fun Z : BandMatrix W 2 ↦ Z * D) from
      (continuous_id.matrix_mul continuous_const).measurable) he
  have hi : MeasurePreserving (fun Z : BandMatrix W 2 ↦ Z⁻¹)
      (revisedCoreGaussianLaw d) (revisedCoreInverseLaw (revisedCoreGaussianLaw d)) :=
    ⟨measurable_complexMatrixInverse,rfl⟩
  apply revisedCore_map_symmetry hi hm (continuous_const.matrix_mul continuous_id).measurable
  intro Z
  rw [Matrix.mul_inv_rev, Matrix.inv_eq_right_inv hD]
  rfl

theorem revisedCore_gaussian_lower {I : Type*} [Fintype I] (hW : 0 < W)
    (d : Fin 2 → R → ℂ) (hd : ∀ b j, ‖d b j‖ ≤ 1)
    (hdet : ∀ᵐ M ∂revisedCoreGaussianLaw d, M.det ≠ 0) (P : Matrix I R ℂ) :
    ENNReal.ofReal (Real.sqrt (matrixSquareMass P)) * ENNReal.ofReal ((W:ℝ)/16) ≤
      ENNReal.ofReal 8 * ∑ i, ∫⁻ M, ENNReal.ofReal ‖revisedCoreImage P i M⁻¹‖
        ∂revisedCoreGaussianLaw d :=
  revisedCore_completion_lower hW _ (revisedCore_gaussian_columnMoment d hd) hdet
    (revisedCore_gaussian_rotations d) (revisedCore_gaussian_signs d) P

end NHBandPoisson
