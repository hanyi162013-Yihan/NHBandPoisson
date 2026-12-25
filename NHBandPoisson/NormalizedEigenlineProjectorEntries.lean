module

public import NHBandPoisson.RingOpenEigenlineRowReadout

/-! The normalized within-block projector records the relative phases
of all row pairs and is invariant under a choice of eigenvector phase. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {W L : ℕ}

def blockNormalizedEigenlineProjector (P : BandMatrix W L) (b : Fin L) : Matrix (Fin W) (Fin W) ℂ :=
  fun r s ↦ P (b, r) (b, s) / (markedBlockMass P b : ℂ)

theorem measurable_blockNormalizedEigenlineProjector (b : Fin L) :
    Measurable (fun P : BandMatrix W L ↦ blockNormalizedEigenlineProjector P b) :=
  measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun s ↦
    (continuous_id.matrix_elem (b, r) (b, s)).measurable.div
      (Complex.continuous_ofReal.measurable.comp (continuous_markedBlockMass b).measurable)

def complexDirectionProjector {I : Type*} (v : I → ℂ) : Matrix I I ℂ :=
  fun r s ↦ v r * conj (v s)

theorem continuous_complexDirectionProjector {I : Type*} : Continuous (complexDirectionProjector (I := I)) :=
  continuous_pi fun r ↦ continuous_pi fun s ↦
    (continuous_apply r).mul (Complex.continuous_conj.comp (continuous_apply s))

theorem complexDirectionProjector_smul_of_unit {I : Type*} {e : ℂ} (he : ‖e‖ = 1) (v : I → ℂ) :
    complexDirectionProjector (e • v) = complexDirectionProjector v := by
  have hUnit : e * conj e = 1 := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, he, one_pow, Complex.ofReal_one]
  ext r s
  change (e * v r) * conj (e * v s) = v r * conj (v s)
  rw [map_mul]
  calc
    _ = (e * conj e) * (v r * conj (v s)) := by ring
    _ = _ := by rw [hUnit, one_mul]

theorem blockNormalizedEigenlineProjector_lineProjector {v : BandVector W L} (b : Fin L)
    (hMass : 0 < blockMass v b) :
    blockNormalizedEigenlineProjector (lineProjector v) b =
      complexDirectionProjector (normalizedGaussianDirection (fun r ↦ v (b, r))) := by
  let t := Real.sqrt (blockMass v b)
  have hPos : 0 < t := Real.sqrt_pos_of_pos hMass
  have hSq : (t : ℂ) ^ 2 = (blockMass v b : ℂ) := by
    exact_mod_cast Real.sq_sqrt hMass.le
  have hNz : (t : ℂ) ≠ 0 := by exact_mod_cast hPos.ne'
  ext r s
  have hMark := markedBlockMass_lineProjector v b
  change (v (b, r) * conj (v (b, s))) / (markedBlockMass (lineProjector v) b : ℂ) =
    ((↑t⁻¹ : ℂ) * v (b, r)) * conj ((↑t⁻¹ : ℂ) * v (b, s))
  rw [hMark, ← hSq, map_mul, Complex.conj_ofReal, Complex.ofReal_inv]
  field_simp [hNz]

theorem blockNormalizedEigenlineProjector_unitaryBlockMark_lineProjector
    (U : BlockUnitaryFamily W L) (z : ℂ) (v : BandVector W L) (b : Fin L)
    (hMass : 0 < blockMass v b) :
    blockNormalizedEigenlineProjector (unitaryBlockMark U (z, lineProjector v)).2 b =
      complexDirectionProjector ((U b).val *ᵥ normalizedGaussianDirection (fun r ↦ v (b, r))) := by
  let A (c : Fin L) := (U c).val
  let D := diagonalBlockMatrix A
  have hMassEq : blockMass (D *ᵥ v) b = blockMass v b :=
    blockMass_diagonalBlockMatrix_mulVec A (fun c ↦ complexUnitary_conjTranspose_mul (U c)) v b
  change blockNormalizedEigenlineProjector (D * lineProjector v * Dᴴ) b = _
  rw [← lineProjector_mulVec,
    blockNormalizedEigenlineProjector_lineProjector b (hMassEq.symm ▸ hMass)]
  congr 1
  let a (r : Fin W) := v (b, r)
  change (↑((Real.sqrt (blockMass (D *ᵥ v) b))⁻¹) : ℂ) • (fun r ↦ (D *ᵥ v) (b, r)) =
    (U b).val *ᵥ ((↑((Real.sqrt (blockMass v b))⁻¹) : ℂ) • a)
  have hBlock : (fun r ↦ (D *ᵥ v) (b, r)) = (U b).val *ᵥ a :=
    funext fun r ↦ diagonalBlockMatrix_mulVec_block A v b r
  rw [hMassEq, Matrix.mulVec_smul, hBlock]

end NHBandPoisson
