module

public import NHBandPoisson.OpenBlockUnitary
public import NHBandPoisson.OpenKernelChartLaw
public import NHBandPoisson.UnitaryDirection

/-! Transport the omitted output direction by a block unitary. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators ComplexConjugate

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- A unit output direction in the omitted block can be the chosen column
of a block unitary. -/
theorem exists_diagonalBlockUnitary_col (i : Site W ℓ) (o : Fin W → ℂ)
    (ho : ∑ j, ‖o j‖ ^ 2 = 1) :
    ∃ U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ,
      (∀ b, U b * (U b)ᴴ = 1) ∧
      (∀ j, (diagonalBlockMatrix U).col i j = if j.1 = i.1 then o j.2 else 0) := by
  obtain ⟨T,_,hT,hrow⟩ := exists_unitary_row i.2 o ho
  let U (b : Fin ℓ) := if b = i.1 then Tᴴ else 1
  refine ⟨U, ?_,?_⟩
  · intro b
    by_cases hb : b = i.1 <;> simp [U, hb, hT]
  · intro j
    by_cases hj : j.1 = i.1
    · rw [Matrix.col_apply]
      change (if j.1 = i.1 then U j.1 j.2 i.2 else 0) = _
      rw [ite_eq_left hj, ite_eq_left hj]
      have hUj : U j.1 = Tᴴ := ite_eq_left hj
      rw [hUj, Matrix.conjTranspose_apply, hrow]
      simp
    · simp [diagonalBlockMatrix, Matrix.col_apply, hj]

/-- Rotate the coordinate-normalized solution so that the omitted output
direction is the corresponding column of the block unitary. -/
noncomputable def openKernelRotatedCandidate (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ)
    (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ) : BandVector W ℓ :=
  let D := diagonalBlockMatrix U
  D *ᵥ pinnedRowCandidate (Dᴴ * A * D) z i

/-- The shifted residual of the rotated candidate is along the omitted
output direction. -/
theorem shiftedBandMatrix_mulVec_openKernelRotatedCandidate
    (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ) (hU : ∀ b, U b * (U b)ᴴ = 1)
    (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ)
    (hB : (principalMinor (shiftedBandMatrix ((diagonalBlockMatrix U)ᴴ * A *
        diagonalBlockMatrix U) z) i).det ≠ 0) :
    shiftedBandMatrix A z *ᵥ openKernelRotatedCandidate U A z i =
      pinnedRowResidual ((diagonalBlockMatrix U)ᴴ * A * diagonalBlockMatrix U) z i •
        (diagonalBlockMatrix U).col i := by
  let D := diagonalBlockMatrix U
  let B := Dᴴ * A * D
  have hD : D * Dᴴ = 1 := diagonalBlockMatrix_mul_conjTranspose U hU
  have hM : D * shiftedBandMatrix B z = shiftedBandMatrix A z * D := by
    unfold shiftedBandMatrix B
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hD, Matrix.one_mul]
  change shiftedBandMatrix A z *ᵥ (D *ᵥ pinnedRowCandidate B z i) =
    pinnedRowResidual B z i • D.col i
  rw [Matrix.mulVec_mulVec, ← hM, ← Matrix.mulVec_mulVec,
    shiftedBandMatrix_mulVec_pinnedRowCandidate B z i hB, Matrix.mulVec_single]
  funext j
  change D j i * pinnedRowResidual B z i = pinnedRowResidual B z i * D j i
  exact mul_comm _ _

/-- The complete normalized block-mass profile has the same Gaussian law
for every block-unitary choice of omitted direction. -/
theorem openKernelRotatedMassProfile_map_eq
    (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ) (hU : ∀ b, U b * (U b)ᴴ = 1)
    (z : ℂ) (i : Site W ℓ) :
    (openMatrixLaw W ℓ).map (fun A b ↦
      blockMass (openKernelRotatedCandidate U A z i) b / totalMass (openKernelRotatedCandidate U A z i)) =
    (openMatrixLaw W ℓ).map (fun A b ↦
      blockMass (pinnedRowCandidate A z i) b / totalMass (pinnedRowCandidate A z i)) := by
  let D := diagonalBlockMatrix U
  let C (A : BandMatrix W ℓ) := Dᴴ * A * D
  let R (A : BandMatrix W ℓ) (b : Fin ℓ) :=
    blockMass (pinnedRowCandidate A z i) b / totalMass (pinnedRowCandidate A z i)
  have hUD (b : Fin ℓ) : (U b)ᴴ * U b = 1 := mul_eq_one_comm.mp (hU b)
  have hC : Measurable C := ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hRC : Measurable (fun A : BandMatrix W ℓ ↦ pinnedRowCandidate A z i) := by
    have hm : Measurable (fun A : BandMatrix W ℓ ↦ (A,z)) := measurable_id.prodMk measurable_const
    change Measurable ((fun q : BandMatrix W ℓ × ℂ ↦ pinnedRowCandidate q.1 q.2 i) ∘
      (fun A : BandMatrix W ℓ ↦ (A,z)))
    exact (measurable_pinnedRowCandidate_joint i).comp hm
  have hR : Measurable R := measurable_pi_iff.mpr fun b ↦
    ((continuous_blockMass b).measurable.comp hRC).div (continuous_totalMass.measurable.comp hRC)
  have he : (fun A b ↦ blockMass (openKernelRotatedCandidate U A z i) b /
      totalMass (openKernelRotatedCandidate U A z i)) = R ∘ C := by
    funext A b
    unfold openKernelRotatedCandidate R C
    rw [blockMass_diagonalBlockMatrix_mulVec U hUD, totalMass_diagonalBlockMatrix_mulVec U hUD]
    rfl
  have hm : (openMatrixLaw W ℓ).map C = openMatrixLaw W ℓ := by
    let V (b : Fin ℓ) := (U b)ᴴ
    have hV : ∀ b, V b * (V b)ᴴ = 1 := fun b ↦ by simpa [V] using hUD b
    have hL : diagonalBlockMatrix V = Dᴴ := (diagonalBlockMatrix_conjTranspose U).symm
    have hR : (diagonalBlockMatrix V)ᴴ = D := by
      rw [hL, Matrix.conjTranspose_conjTranspose]
    have hh := openMatrixLaw_map_diagonalBlock_conjugation V hV
    rwa [hR, hL] at hh
  rw [he, ← Measure.map_map hR hC, hm]

end NHBandPoisson
