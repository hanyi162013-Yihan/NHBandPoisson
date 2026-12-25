module

public import NHBandPoisson.RevisedOpenUnitary

/-! Equivariance and scale invariance of the constrained expectation,
followed by passage to aligned, normalized logarithmic mass profiles. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal Matrix

namespace NHBandPoisson.RevisedOpen

variable {W ℓ n : ℕ}

def residualMean (N : BandMatrix W ℓ → ℝ) (z : ℂ) (v : BandVector W ℓ) : ℝ≥0∞ :=
  ∫⁻ A, ENNReal.ofReal (N (openKernelFullResidual v (shiftedBandMatrix A z)))
    ∂openMatrixLaw W ℓ

variable {N : BandMatrix W ℓ → ℝ}

theorem measurable_residualMean (hN : Continuous N) :
    Measurable (fun p : ℂ × BandVector W ℓ ↦ residualMean N p.1 p.2) := by
  have hCore : Measurable (fun q : (ℂ × BandVector W ℓ) × BandMatrix W ℓ ↦
      openKernelFullResidual q.1.2 (shiftedBandMatrix q.2 q.1.1)) := by
    let T (q : (ℂ × BandVector W ℓ) × BandMatrix W ℓ) : BandVector W ℓ × BandMatrix W ℓ :=
      (q.1.2,shiftedBandMatrix q.2 q.1.1)
    have hT : Continuous T := (continuous_snd.comp continuous_fst).prodMk
      (continuous_snd.sub ((continuous_fst.comp continuous_fst).smul continuous_const))
    exact measurable_openKernelFullResidual_joint.comp hT.measurable
  exact (ENNReal.measurable_ofReal.comp
    (hN.measurable.comp hCore)).lintegral_prod_right'

theorem residualMean_smul (N : BandMatrix W ℓ → ℝ) (z : ℂ) {c : ℂ} (hc : c≠0) (v : BandVector W ℓ) :
    residualMean N z (c • v)=residualMean N z v := by
  unfold residualMean
  simp_rw [openKernelFullResidual_smul_input hc]

theorem residualMean_diagonalBlock_mulVec (hN : Continuous N) (hI : BlockInvariant N) (z : ℂ)
    (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ) (hU : ∀ b, U b * (U b)ᴴ = 1)
    (v : BandVector W ℓ) :
    residualMean N z (diagonalBlockMatrix U *ᵥ v)=residualMean N z v := by
  let D := diagonalBlockMatrix U
  let μ := openMatrixLaw W ℓ
  let F (A : BandMatrix W ℓ) := ENNReal.ofReal
    (N (openKernelFullResidual (D *ᵥ v) (shiftedBandMatrix A z)))
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    (hN.comp ((continuous_openKernelFullResidual _).comp (continuous_shiftedBandMatrix z))).measurable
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
    hI U hU]

theorem residualMean_eq_aligned (hN : Continuous N) (hI : BlockInvariant N) (z : ℂ) (a : Fin W) (v : BandVector W ℓ) :
    residualMean N z v=residualMean N z (alignedVector a (blockMass v)) := by
  obtain ⟨U,hU,_,hUv⟩ := exists_diagonalBlock_mulVec_eq_aligned a v
  rw [← hUv,residualMean_diagonalBlock_mulVec hN hI z U hU]

theorem conditionedValue_eq_residualMean (hN : Continuous N) (z : ℂ)
    (v : BandVector W ℓ) (hv : ∀ j, v j≠0) :
    conditionedValue N v z=residualMean N z v := by
  have hG : Measurable (fun A : BandMatrix W ℓ ↦
      ENNReal.ofReal (N (openKernelFullResidual v (shiftedBandMatrix A z)))) :=
    ENNReal.measurable_ofReal.comp
      (hN.comp ((continuous_openKernelFullResidual _).comp (continuous_shiftedBandMatrix z))).measurable
  unfold residualMean
  rw [openMatrixLaw_map_rowsFull,lintegral_map hG continuous_assembleOpenKernelRowsFull.measurable]
  apply lintegral_congr
  intro y
  change ENNReal.ofReal (N (shiftedBandMatrix (openProjectiveConditionedMatrix v z y) z))=_
  rw [shifted_openProjectiveConditionedMatrix_eq_fullResidual z v hv]

theorem residualMean_eq_logProfile {N : BandMatrix W (n+1) → ℝ} (hN : Continuous N) (hI : BlockInvariant N)
    (z : ℂ) (a : Fin W)
    (v : BandVector W (n+1)) (hv : ∀ b, 0<blockMass v b) :
    residualMean N z v=
      residualMean N z (alignedVector a (pinnedProfileMass (logMassProfile v))) := by
  let m := blockMass v 0
  let c : ℂ := ((Real.sqrt m:ℂ))⁻¹
  have hm : 0<m := hv 0
  have hs : 0<Real.sqrt m := Real.sqrt_pos.mpr hm
  have hc : c≠0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne')
  have hmass : blockMass (c • v)=pinnedProfileMass (logMassProfile v) := by
    have hcoeff : ‖c‖^2=m⁻¹ := by
      unfold c
      rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,inv_pow,Real.sq_sqrt hm.le]
    funext b
    rw [blockMass_smul,hcoeff]
    refine Fin.cases ?_ (fun j ↦ ?_) b
    · exact inv_mul_cancel₀ hm.ne'
    · simp only [pinnedProfileMass,Fin.cons_succ,logMassProfile,Real.exp_sub,Real.exp_log (hv _),div_eq_mul_inv]
      exact mul_comm _ _
  rw [← residualMean_smul N z hc v,residualMean_eq_aligned hN hI z a (c • v),hmass]

end NHBandPoisson.RevisedOpen
