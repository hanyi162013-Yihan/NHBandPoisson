module

public import NHBandPoisson.OpenProjectiveKacRice
public import NHBandPoisson.OpenKernelProjectedEquivariance
public import NHBandPoisson.OpenKernelRowMoments
public import NHBandPoisson.OpenKernelHomogeneity
public import NHBandPoisson.InvariantJacobian
public import NHBandPoisson.AlignedJacobian

/-! The ordinary open eigenpair Jacobian in invariant right-line
coordinates, with every row constrained. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def expectedOpenInvariantJacobian (z : ℂ) (v : BandVector W ℓ) : ℝ≥0∞ :=
  ∫⁻ A, ENNReal.ofReal (‖(openKernelFullResidual v (shiftedBandMatrix A z)).charpoly.coeff 1‖^2)
    ∂openMatrixLaw W ℓ

theorem measurable_expectedOpenInvariantJacobian :
    Measurable (fun p : ℂ × BandVector W ℓ ↦ expectedOpenInvariantJacobian p.1 p.2) := by
  have hCore : Measurable (fun q : (ℂ × BandVector W ℓ) × BandMatrix W ℓ ↦
      openKernelFullResidual q.1.2 (shiftedBandMatrix q.2 q.1.1)) := by
    let T (q : (ℂ × BandVector W ℓ) × BandMatrix W ℓ) : BandVector W ℓ × BandMatrix W ℓ :=
      (q.1.2,shiftedBandMatrix q.2 q.1.1)
    have hT : Continuous T := (continuous_snd.comp continuous_fst).prodMk
      (continuous_snd.sub ((continuous_fst.comp continuous_fst).smul continuous_const))
    exact measurable_openKernelFullResidual_joint.comp hT.measurable
  exact (ENNReal.measurable_ofReal.comp
    ((((continuous_charpoly_coeff 1).measurable.comp hCore).norm.pow_const 2))).lintegral_prod_right'

theorem expectedOpenInvariantJacobian_smul (z : ℂ) {c : ℂ} (hc : c≠0) (v : BandVector W ℓ) :
    expectedOpenInvariantJacobian z (c • v)=expectedOpenInvariantJacobian z v := by
  unfold expectedOpenInvariantJacobian
  simp_rw [openKernelFullResidual_smul_input hc]

theorem expectedOpenInvariantJacobian_diagonalBlock_mulVec (z : ℂ)
    (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ) (hU : ∀ b, U b * (U b)ᴴ = 1)
    (v : BandVector W ℓ) :
    expectedOpenInvariantJacobian z (diagonalBlockMatrix U *ᵥ v)=expectedOpenInvariantJacobian z v := by
  let D := diagonalBlockMatrix U
  let μ := openMatrixLaw W ℓ
  let F (A : BandMatrix W ℓ) := ENNReal.ofReal
    (‖(openKernelFullResidual (D *ᵥ v) (shiftedBandMatrix A z)).charpoly.coeff 1‖^2)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    (((continuous_charpoly_coeff 1).comp ((continuous_openKernelFullResidual _).comp
      (continuous_shiftedBandMatrix z))).norm.pow 2).measurable
  have hm : MeasurePreserving (fun A ↦ D * A * Dᴴ) μ μ :=
    ⟨((continuous_const.mul continuous_id).mul continuous_const).measurable,
      openMatrixLaw_map_diagonalBlock_conjugation U hU⟩
  change (∫⁻ A, F A ∂μ) = _
  rw [← hm.lintegral_comp hF]
  apply lintegral_congr_ae
  filter_upwards [ae_openShiftedBandMatrix_off_support (W := W) (ℓ := ℓ) z] with A hA
  have hD : D * Dᴴ = 1 := diagonalBlockMatrix_mul_conjTranspose U hU
  have hU' (b : Fin ℓ) : (U b)ᴴ * U b = 1 := mul_eq_one_comm.mp (hU b)
  have hZ : shiftedBandMatrix (D * A * Dᴴ) z = D * shiftedBandMatrix A z * Dᴴ := by
    rw [shiftedBandMatrix,shiftedBandMatrix,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
      Matrix.sub_mul,Matrix.smul_mul,hD]
  unfold F
  rw [hZ,openKernelFullResidual_diagonalBlock_conjugation U hU' v _ hA,
    charpoly_unitary_conjugation D _ (diagonalBlockMatrix_conjTranspose_mul U hU')]

theorem expectedOpenInvariantJacobian_eq_aligned (z : ℂ) (a : Fin W) (v : BandVector W ℓ) :
    expectedOpenInvariantJacobian z v=expectedOpenInvariantJacobian z (alignedVector a (blockMass v)) := by
  obtain ⟨U,hU,_,hUv⟩ := exists_diagonalBlock_mulVec_eq_aligned a v
  rw [← hUv,expectedOpenInvariantJacobian_diagonalBlock_mulVec z U hU]

theorem shifted_openProjectiveConditionedMatrix_eq_fullResidual (z : ℂ)
    (v : BandVector W ℓ) (hv : ∀ j, v j≠0) (y : OpenKernelRows W ℓ) :
    shiftedBandMatrix (openProjectiveConditionedMatrix v z y) z =
      openKernelFullResidual v (shiftedBandMatrix (assembleOpenKernelRowsFull y) z) := by
  ext r j
  by_cases hj : OpenAdjacent r.1 j.1
  · let k : OpenKernelActive r := ⟨j,hj⟩
    let b (s : OpenKernelActive r) := (z • (1 : BandMatrix W ℓ)) r s.val
    have hRow : (fun s : OpenKernelActive r ↦
        shiftedBandMatrix (assembleOpenKernelRowsFull y) z r s.val)=y r-b := by
      funext s
      simp [b,shiftedBandMatrix,assembleOpenKernelRowsFull,s.property]
    have hReg := congrFun (gaussianRowAtAction_coeff_div
      (fun s : OpenKernelActive r ↦ v s.val) (y r) z (hv r)) k
    have hS := congrFun (gaussianRowResidual_sub_eq_regressed_sub
      (fun s : OpenKernelActive r ↦ v s.val) (y r) b) k
    rw [show gaussianRowAction (fun s : OpenKernelActive r ↦ v s.val) b = z*v r
      from gaussianRowAction_openDiagonal v z r] at hS
    change _ = openKernelFullResidual v (shiftedBandMatrix (assembleOpenKernelRowsFull y) z) r k.val
    rw [openKernelFullResidual_active,hRow,hS]
    rw [Pi.sub_apply,mul_comm z, ← hReg]
    simp [b,k,shiftedBandMatrix,openProjectiveConditionedMatrix,
      openProjectiveRowCoefficients,assembleOpenKernelRowsFull,hj]
    rfl
  · have hne : r ≠ j := fun he ↦ hj (Or.inl (congrArg Prod.fst he))
    have hz : shiftedBandMatrix (assembleOpenKernelRowsFull y) z r j = 0 := by
      simp [shiftedBandMatrix,assembleOpenKernelRowsFull,hj,hne]
    rw [openKernelFullResidual_off_support _ _ hz hj]
    simp [shiftedBandMatrix,openProjectiveConditionedMatrix,assembleOpenKernelRowsFull,hj,hne]

theorem expectedOpenPinnedSquaredJacobian_eq_invariant (i : Site W ℓ) {x : BandVector W ℓ}
    (hx : x∈pinnedDomain i) :
    expectedOpenPinnedSquaredJacobian i x=expectedOpenInvariantJacobian (x i) (pinnedVector i x) := by
  let v := pinnedVector i x
  let z := x i
  let G (A : BandMatrix W ℓ) :=
    ENNReal.ofReal (‖(openKernelFullResidual v (shiftedBandMatrix A z)).charpoly.coeff 1‖^2)
  have hG : Measurable G := ENNReal.measurable_ofReal.comp
    (((continuous_charpoly_coeff 1).comp ((continuous_openKernelFullResidual _).comp
      (continuous_shiftedBandMatrix z))).norm.pow 2).measurable
  change (∫⁻ y, ENNReal.ofReal (‖openProjectiveJacobian i x y‖^2) ∂openKernelRowsLaw W ℓ)=
    ∫⁻ A, G A ∂openMatrixLaw W ℓ
  rw [openMatrixLaw_map_rowsFull,lintegral_map hG continuous_assembleOpenKernelRowsFull.measurable]
  apply lintegral_congr
  intro y
  have hV (b : Fin ℓ) : 0<∑ j, ‖openKernelInput v b j‖^2 := by
    refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ?_
    refine ⟨(b,i.2),Finset.mem_univ _,?_⟩
    have hb : OpenAdjacent b b := Or.inl rfl
    change 0<‖(if OpenAdjacent b b then v (b,i.2) else 0)‖^2
    rw [if_pos hb]
    exact sq_pos_of_pos (norm_pos_iff.mpr (hx (b,i.2)))
  have hSupp (r j : Site W ℓ) (h : ¬ OpenAdjacent r.1 j.1) :
      shiftedBandMatrix (assembleOpenKernelRowsFull y) z r j=0 := by
    have hn : r≠j := fun he ↦ h (Or.inl (congrArg Prod.fst he))
    simp [shiftedBandMatrix,assembleOpenKernelRowsFull,h,hn]
  let B := openProjectiveConditionedMatrix v z y
  have he : shiftedBandMatrix B z *ᵥ v=0 := by
    rw [shifted_openProjectiveConditionedMatrix_eq_fullResidual z v hx]
    exact openKernelFullResidual_mulVec_eq_zero _ _ hSupp hV
  have hEig : B *ᵥ v=z • v := by
    rw [shiftedBandMatrix,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] at he
    exact sub_eq_zero.mp he
  have hJac := norm_det_pinnedResidualJacobian_eq_charpoly_coeff B i x hEig
  change ENNReal.ofReal (‖(pinnedResidualJacobianMatrix B i x).det‖^2)=G (assembleOpenKernelRowsFull y)
  rw [hJac]
  change ENNReal.ofReal (‖(shiftedBandMatrix B z).charpoly.coeff 1‖^2)=_
  rw [shifted_openProjectiveConditionedMatrix_eq_fullResidual z v hx]

end NHBandPoisson
