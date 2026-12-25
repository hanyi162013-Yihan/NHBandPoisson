module

public import NHBandPoisson.OpenKernelProjectedWeight
public import NHBandPoisson.OpenKernelGramChart

/-! Joint measurability and unitary covariance of the projected density. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix NNReal ENNReal ComplexConjugate

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem continuous_kernelEmbeddedDirection (b : Fin ℓ) :
    Continuous (kernelEmbeddedDirection (W := W) b) := by
  apply continuous_pi
  intro j
  unfold kernelEmbeddedDirection
  split
  · exact continuous_apply j.2
  · exact continuous_const

theorem continuous_kernelProjectedGram (b : Fin ℓ) :
    Continuous (fun p : BandMatrix W ℓ × (Fin W → ℂ) ↦ kernelProjectedGram p.1 b p.2) := by
  let Q := BandMatrix W ℓ × (Fin W → ℂ)
  let o (p : Q) := kernelEmbeddedDirection b p.2
  let R (p : Q) := (p.1 * p.1ᴴ).adjugate
  have ho : Continuous o := (continuous_kernelEmbeddedDirection b).comp continuous_snd
  have hct : Continuous (fun p : Q ↦ p.1ᴴ) := by
    apply continuous_matrix
    intro j k
    change Continuous (fun p : Q ↦ star (p.1 k j))
    have hk : Continuous (fun A : BandMatrix W ℓ ↦ A k) := continuous_apply k
    exact Complex.continuous_conj.comp
      (((continuous_apply j).comp hk).comp continuous_fst)
  have hR : Continuous R := (continuous_fst.matrix_mul hct).matrix_adjugate
  exact Complex.continuous_re.comp (continuous_directionInner.comp
    (ho.prodMk (hR.matrix_mulVec ho)))

theorem measurable_openKernelProjectedActionDensity_joint (z : ℂ) (i : Site W ℓ) :
    Measurable (fun p : (Fin W → ℂ) × BandVector W ℓ ↦ openKernelProjectedActionDensity z i p.1 p.2) := by
  let P := (Fin W → ℂ) × BandVector W ℓ
  have hS (b : Fin ℓ) : Continuous (fun p : P ↦ openKernelNeighborMass p.2 b) :=
    (continuous_openKernelNeighborMass b).comp continuous_snd
  have hμ (b : Fin ℓ) : Continuous (fun p : P ↦ blockMass p.2 b) :=
    (continuous_blockMass b).comp continuous_snd
  have hθ : Continuous (fun p : P ↦ ‖directionInner p.1 (fun j ↦ p.2 (i.1,j))‖^2) := by
    have hv : Continuous (fun p : P ↦ fun j : Fin W ↦ p.2 (i.1,j)) :=
      continuous_pi fun j ↦ (continuous_apply (i.1,j)).comp continuous_snd
    exact ((continuous_directionInner.comp (continuous_fst.prodMk hv)).norm.pow 2)
  let σ : ℝ := ((6 * (W : ℝ≥0))⁻¹ : ℝ≥0)
  let S (p : P) := openKernelNeighborMass p.2
  let θ (p : P) := ‖directionInner p.1 (fun j ↦ p.2 (i.1,j))‖^2
  have hprod : Measurable (fun p : P ↦ ∏ b, (S p b)⁻¹^W) :=
    Finset.measurable_fun_prod _ fun b _ ↦ ((hS b).measurable.inv).pow_const W
  have hsum : Measurable (fun p : P ↦ ∑ b, blockMass p.2 b / S p b) :=
    Finset.measurable_sum _ fun b _ ↦ (hμ b).measurable.div (hS b).measurable
  have hr : Measurable (fun p : P ↦ θ p / S p i.1) := hθ.measurable.div (hS i.1).measurable
  have hd : Measurable (fun p : P ↦ (S p i.1 * ∏ b, (S p b)⁻¹^W)) :=
    (hS i.1).measurable.mul hprod
  have he := Real.continuous_exp.measurable.comp ((hsum.sub hr).const_mul (-(‖z‖^2/(2*σ))))
  exact ENNReal.measurable_ofReal.comp ((hd.const_mul (((2 * Real.pi * σ)⁻¹)^
    Fintype.card (DeletedSite i))).mul he)

theorem measurable_openKernelProjectedGramWeight_joint (z : ℂ) (i : Site W ℓ) :
    Measurable (fun p : (Fin W → ℂ) × BandVector W ℓ ↦ openKernelProjectedGramWeight z i p.1 p.2) := by
  let Q := ((Fin W → ℂ) × BandVector W ℓ) × BandMatrix W ℓ
  let A (p : Q) := openKernelFullResidual p.1.2 (shiftedBandMatrix p.2 z)
  have hA : Measurable A := by
    change Measurable ((fun p : BandVector W ℓ × BandMatrix W ℓ ↦ openKernelFullResidual p.1 p.2) ∘
      fun p : Q ↦ (p.1.2,shiftedBandMatrix p.2 z))
    exact measurable_openKernelFullResidual_joint.comp (measurable_fst.snd.prodMk
      ((continuous_shiftedBandMatrix z).measurable.comp measurable_snd))
  have hm : Measurable (fun p : Q ↦ ENNReal.ofReal (kernelProjectedGram (A p) i.1 p.1.1)) := by
    change Measurable ((ENNReal.ofReal ∘
      (fun p : BandMatrix W ℓ × (Fin W → ℂ) ↦ kernelProjectedGram p.1 i.1 p.2)) ∘
        (fun p : Q ↦ (A p,p.1.1)))
    exact (ENNReal.measurable_ofReal.comp (continuous_kernelProjectedGram i.1).measurable).comp
      (hA.prodMk measurable_fst.fst)
  exact hm.lintegral_prod_right'

theorem measurable_openKernelProjectedWeight_joint (z : ℂ) (i : Site W ℓ) :
    Measurable (fun p : (Fin W → ℂ) × BandVector W ℓ ↦ openKernelProjectedWeight z i p.1 p.2) :=
  ((ENNReal.measurable_ofReal.comp
    ((continuous_directionLengthSq.pow _).measurable.comp measurable_snd)).mul
    (measurable_openKernelProjectedActionDensity_joint z i)).mul
      (measurable_openKernelProjectedGramWeight_joint z i)

theorem openKernelProjectedGramWeight_unitary (z : ℂ) (i : Site W ℓ)
    (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ) (hU : ∀ b, U b * (U b)ᴴ = 1)
    (o : Fin W → ℂ) (v : BandVector W ℓ) :
    openKernelProjectedGramWeight z i (U i.1 *ᵥ o) (diagonalBlockMatrix U *ᵥ v) =
      openKernelProjectedGramWeight z i o v := by
  let D := diagonalBlockMatrix U
  let ν := openMatrixLaw W ℓ
  let F (A : BandMatrix W ℓ) := ENNReal.ofReal (kernelProjectedGram
    (openKernelFullResidual (D *ᵥ v) (shiftedBandMatrix A z)) i.1 (U i.1 *ᵥ o))
  have hD : D * Dᴴ = 1 := diagonalBlockMatrix_mul_conjTranspose U hU
  have hF : Measurable F := by
    have hR : Continuous (fun A : BandMatrix W ℓ ↦ openKernelFullResidual (D *ᵥ v) (shiftedBandMatrix A z)) :=
      (continuous_openKernelFullResidual _).comp (continuous_shiftedBandMatrix z)
    exact ENNReal.measurable_ofReal.comp
      ((continuous_kernelProjectedGram i.1).comp (hR.prodMk continuous_const)).measurable
  have hm : MeasurePreserving (fun A ↦ D * A * Dᴴ) ν ν :=
    ⟨((continuous_const.mul continuous_id).mul continuous_const).measurable,
      openMatrixLaw_map_diagonalBlock_conjugation U hU⟩
  change (∫⁻ A, F A ∂ν) = _
  rw [← hm.lintegral_comp hF]
  apply lintegral_congr_ae
  filter_upwards [ae_openShiftedBandMatrix_off_support (W := W) (ℓ := ℓ) z] with A hA
  have hU' (b : Fin ℓ) : (U b)ᴴ * U b = 1 := mul_eq_one_comm.mp (hU b)
  have hZ : shiftedBandMatrix (D * A * Dᴴ) z = D * shiftedBandMatrix A z * Dᴴ := by
    rw [shiftedBandMatrix,shiftedBandMatrix,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
      Matrix.sub_mul,Matrix.smul_mul,hD]
  unfold F
  rw [hZ,openKernelFullResidual_diagonalBlock_conjugation U hU' v _ hA,
    kernelProjectedGram_conjugation _ U hU]

theorem openKernelProjectedWeight_unitary (z : ℂ) (i : Site W ℓ)
    (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ) (hU : ∀ b, U b * (U b)ᴴ = 1)
    (o : Fin W → ℂ) (v : BandVector W ℓ) :
    openKernelProjectedWeight z i (U i.1 *ᵥ o) (diagonalBlockMatrix U *ᵥ v) =
      openKernelProjectedWeight z i o v := by
  have hN : directionLengthSq (diagonalBlockMatrix U *ᵥ v) = directionLengthSq v :=
    sum_norm_sq_mulVec_of_conjTranspose_mul_eq_one _ (diagonalBlockMatrix_conjTranspose_mul U
      (fun b ↦ mul_eq_one_comm.mp (hU b))) _
  unfold openKernelProjectedWeight
  rw [hN,openKernelProjectedActionDensity_unitary z i U hU o v,
    openKernelProjectedGramWeight_unitary z i U hU o v]

end NHBandPoisson
