module

public import NHBandPoisson.KernelProjectedGram
public import NHBandPoisson.OpenKernelBlockDensity

/-! Explicit dependence of the homogeneous kernel weight on the
omitted output direction. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix ENNReal NNReal ComplexConjugate

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem continuous_openKernelNeighborMass (b : Fin ℓ) :
    Continuous (fun v : BandVector W ℓ ↦ openKernelNeighborMass v b) := by
  unfold openKernelNeighborMass
  exact continuous_finsetSum _ fun c _ ↦ continuous_blockMass c.val

theorem openKernelNeighborMass_diagonalBlock_mulVec (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ)
    (hU : ∀ b, (U b)ᴴ * U b = 1) (v : BandVector W ℓ) (b : Fin ℓ) :
    openKernelNeighborMass (diagonalBlockMatrix U *ᵥ v) b = openKernelNeighborMass v b := by
  unfold openKernelNeighborMass
  apply Finset.sum_congr rfl
  intro c _
  exact blockMass_diagonalBlockMatrix_mulVec U hU v c.val

/-- The Gaussian action density when the retained equations are projected
onto the orthogonal complement of a unit direction in the omitted block. -/
noncomputable def openKernelProjectedActionDensity (z : ℂ) (i : Site W ℓ)
    (o : Fin W → ℂ) (v : BandVector W ℓ) : ℝ≥0∞ :=
  openKernelBlockActionFormula z i v (‖directionInner o (fun j ↦ v (i.1,j))‖^2)

theorem directionInner_coordinateBasis (a : Fin W) (v : Fin W → ℂ) :
    directionInner (Pi.single a (1 : ℂ)) v = v a := by
  unfold directionInner
  rw [Finset.sum_eq_single a]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem openKernelProjectedActionDensity_basis (hW : 0 < W) (z : ℂ)
    (i : Site W ℓ) (v : BandVector W ℓ) (hS : ∀ b, 0 < openKernelNeighborMass v b) :
    openKernelProjectedActionDensity z i (Pi.single i.2 (1 : ℂ)) v =
      openKernelRawActionDensity z i v := by
  rw [openKernelRawActionDensity_eq_block_formula hW z i v hS]
  simp [openKernelProjectedActionDensity,openKernelBlockActionFormula,directionInner_coordinateBasis]

theorem openKernelProjectedActionDensity_unitary (z : ℂ) (i : Site W ℓ)
    (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ) (hU : ∀ b, U b * (U b)ᴴ = 1)
    (o : Fin W → ℂ) (v : BandVector W ℓ) :
    openKernelProjectedActionDensity z i (U i.1 *ᵥ o) (diagonalBlockMatrix U *ᵥ v) =
      openKernelProjectedActionDensity z i o v := by
  have hU' (b : Fin ℓ) : (U b)ᴴ * U b = 1 := mul_eq_one_comm.mp (hU b)
  have hv : (fun j ↦ (diagonalBlockMatrix U *ᵥ v) (i.1,j)) =
      U i.1 *ᵥ (fun j ↦ v (i.1,j)) :=
    funext fun j ↦ diagonalBlockMatrix_mulVec_block U v i.1 j
  unfold openKernelProjectedActionDensity openKernelBlockActionFormula
  dsimp only
  simp_rw [hv, directionInner_unitary_mulVec _ (hU' i.1),
    openKernelNeighborMass_diagonalBlock_mulVec U hU', blockMass_diagonalBlockMatrix_mulVec U hU']

noncomputable def openKernelProjectedGramWeight (z : ℂ) (i : Site W ℓ)
    (o : Fin W → ℂ) (v : BandVector W ℓ) : ℝ≥0∞ :=
  ∫⁻ A, ENNReal.ofReal (kernelProjectedGram (openKernelFullResidual v (shiftedBandMatrix A z)) i.1 o)
    ∂openMatrixLaw W ℓ

theorem openKernelProjectedGramWeight_basis (z : ℂ) (i : Site W ℓ) (v : BandVector W ℓ) :
    openKernelProjectedGramWeight z i (Pi.single i.2 (1 : ℂ)) v = openKernelGramWeight z i v := by
  unfold openKernelProjectedGramWeight openKernelGramWeight openKernelRetainedGram
  simp_rw [kernelProjectedGram_basis]

/-- The projected law, including its constraint density, expressed as a
scale-free weight relative to the Gaussian projective reference. -/
noncomputable def openKernelProjectedWeight (z : ℂ) (i : Site W ℓ)
    (o : Fin W → ℂ) (v : BandVector W ℓ) : ℝ≥0∞ :=
  ENNReal.ofReal ((directionLengthSq v)^Fintype.card (DeletedSite i)) *
    openKernelProjectedActionDensity z i o v * openKernelProjectedGramWeight z i o v

theorem openKernelProjectedWeight_basis (hW : 0 < W) (z : ℂ)
    (i : Site W ℓ) (v : BandVector W ℓ) (hS : ∀ b, 0 < openKernelNeighborMass v b) :
    openKernelProjectedWeight z i (Pi.single i.2 (1 : ℂ)) v = openKernelProjectiveWeight z i v := by
  rw [openKernelProjectedWeight, openKernelProjectiveWeight,
    openKernelProjectedActionDensity_basis hW z i v hS, openKernelProjectedGramWeight_basis]

end NHBandPoisson
