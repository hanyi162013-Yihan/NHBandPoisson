module

public import NHBandPoisson.OpenKernelAlignedIncrementLaw
public import NHBandPoisson.KernelAnchoredRowCofactors
public import NHBandPoisson.OpenKernelEnergy

/-! The terminal-angle Gaussian energy and anchored tangent moment
in the aligned free-increment formula. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix ENNReal NNReal ComplexConjugate

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem directionInner_alignedBlock (a : Fin W) (o : Fin W → ℂ) (μ : Fin ℓ → ℝ) (b : Fin ℓ) :
    directionInner o (fun j ↦ alignedVector a μ (b,j)) = conj (o a) * (Real.sqrt (μ b) : ℂ) := by
  unfold directionInner
  rw [Finset.sum_eq_single a]
  · simp [alignedVector]
  · intro j _ hj
    simp [alignedVector,hj]
  · simp

theorem norm_alignedVector_coord_sq (a : Fin W) (μ : Fin ℓ → ℝ) (b : Fin ℓ) (hb : 0 ≤ μ b) :
    ‖alignedVector a μ (b,a)‖^2 = μ b := by
  simp [alignedVector,Complex.norm_real,Real.norm_eq_abs,Real.sq_sqrt hb]

theorem directionLengthSq_alignedVector (a : Fin W) (μ : Fin ℓ → ℝ) (hμ : ∀ b, 0 ≤ μ b) :
    directionLengthSq (alignedVector a μ) = ∑ b, μ b := by
  unfold directionLengthSq
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun b _ ↦ blockMass_alignedVector a μ b (hμ b)

/-- The mass-independent constant in the Gaussian constraint factor.
Its angular dependence is the terminal energy's constant term. -/
noncomputable def openKernelThetaConstant (z : ℂ) (i : Site W ℓ) (θ : ℝ) : ℝ :=
  let σ : ℝ := ((6 * (W : ℝ≥0))⁻¹ : ℝ≥0)
  let Q := openKernelEnergyCoefficient (‖z‖^2) θ i
  ((2 * Real.pi * σ)⁻¹)^Fintype.card (DeletedSite i) * (3 : ℝ)⁻¹^(W*ℓ) *
    Real.exp (-(W : ℝ) * ∑ b, Q b)

theorem openKernelProjectedActionDensity_eq_alignedEnergy (hW : 0 < W) (z : ℂ)
    (i : Site W ℓ) (o : Fin W → ℂ) (μ : Fin ℓ → ℝ) (hμ : ∀ b, 0 < μ b) :
    let θ := ‖o i.2‖^2
    let v := alignedVector i.2 μ
    openKernelProjectedActionDensity z i o v =
      ENNReal.ofReal (openKernelThetaConstant z i θ *
        (openKernelNeighborMass v i.1 * ∏ b, (μ b)⁻¹^W) *
        Real.exp (-(W : ℝ) * openKernelEnergyWithOmission (‖z‖^2) θ i v)) := by
  let θ := ‖o i.2‖^2
  let v := alignedVector i.2 μ
  have hB (b : Fin ℓ) : blockMass v b = μ b := blockMass_alignedVector i.2 μ b (hμ b).le
  have hp : ‖directionInner o (fun j ↦ v (i.1,j))‖^2 = θ * μ i.1 := by
    dsimp only [v]
    rw [directionInner_alignedBlock, norm_mul,mul_pow,Complex.norm_conj,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hμ _).le]
  change openKernelProjectedActionDensity z i o v = _
  unfold openKernelProjectedActionDensity
  rw [hp,openKernelBlockActionFormula_eq_energy hW z i v _ (fun b ↦ by rw [hB]; exact hμ b)]
  simp_rw [hB, mul_div_cancel_right₀ θ (hμ i.1).ne']
  rfl

/-- The open-chain energy in the projected Gibbs formula equals the same
path potential with terminal coefficient adjusted for the omitted share. -/
theorem openKernelEnergyWithOmission_eq_openPathPotential {W n : ℕ}
    (q θ : ℝ) (i : Site W (n+1)) (v : BandVector W (n+1)) (hμ : ∀ b, 0 < blockMass v b) :
    openKernelEnergyWithOmission q θ i v =
      openPathPotential (openKernelEnergyCoefficient q θ i) (pathLogMassIncrements (blockMass v)) := by
  unfold openKernelEnergyWithOmission openPathPotential
  apply Finset.sum_congr rfl
  intro b _
  rw [openKernelNeighborMass_div_eq_openPathVertexRatio v hμ b]

theorem ae_openKernelFullResidual_mulVec_eq_zero (z : ℂ) (v : BandVector W ℓ)
    (hμ : ∀ b, 0 < blockMass v b) :
    ∀ᵐ A ∂openMatrixLaw W ℓ, openKernelFullResidual v (shiftedBandMatrix A z) *ᵥ v = 0 := by
  filter_upwards [ae_openShiftedBandMatrix_off_support (W := W) (ℓ := ℓ) z] with A hA
  apply openKernelFullResidual_mulVec_eq_zero _ _ hA
  intro b
  obtain ⟨j,hj⟩ := exists_blockCoord_ne_zero_of_blockMass_pos v b (hμ b)
  have hp : 0 < ‖openKernelInput v b (b,j)‖^2 := by
    have hb : OpenAdjacent b ((b,j) : Site W ℓ).1 := Or.inl rfl
    rw [openKernelInput,ite_eq_left hb]
    exact sq_pos_of_pos (norm_pos_iff.mpr hj)
  exact hp.trans_le (Finset.single_le_sum (f := fun j : Site W ℓ ↦ ‖openKernelInput v b j‖^2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (b,j)))

/-- The aligned projected Gram expectation factors into the anchor
length correction and the squared contraction of the signed row minors. -/
theorem openKernelProjectedGramWeight_eq_alignedCofactors (z : ℂ) (i : Site W ℓ)
    (o : Fin W → ℂ) (ho : directionLengthSq o = 1) (μ : Fin ℓ → ℝ) (hμ : ∀ b, 0 < μ b) :
    let v := alignedVector i.2 μ
    openKernelProjectedGramWeight z i o v =
      ENNReal.ofReal ((∑ b, μ b) / μ i.1) *
        ∫⁻ A, ENNReal.ofReal (‖∑ d, kernelAnchoredRowCofactor
          (openKernelFullResidual v (shiftedBandMatrix A z)) i d * o d‖^2) ∂openMatrixLaw W ℓ := by
  let v := alignedVector i.2 μ
  let f (A : BandMatrix W ℓ) := ENNReal.ofReal (‖∑ d, kernelAnchoredRowCofactor
    (openKernelFullResidual v (shiftedBandMatrix A z)) i d * o d‖^2)
  have hR : Continuous (fun A : BandMatrix W ℓ ↦ openKernelFullResidual v (shiftedBandMatrix A z)) :=
    (continuous_openKernelFullResidual v).comp (continuous_shiftedBandMatrix z)
  have hf : Measurable f := by
    apply ENNReal.measurable_ofReal.comp
    apply Continuous.measurable
    apply Continuous.pow (n := 2)
    apply Continuous.norm
    apply continuous_finsetSum
    intro d _
    exact ((continuous_adjugate_apply i (i.1,d)).comp hR).mul continuous_const
  have hB (b : Fin ℓ) : 0 < blockMass v b := by rw [blockMass_alignedVector _ _ _ (hμ b).le]; exact hμ b
  have hi : v i ≠ 0 := by
    have h : ‖v i‖^2 = μ i.1 := norm_alignedVector_coord_sq i.2 μ i.1 (hμ _).le
    intro hi
    rw [hi,norm_zero,zero_pow (by norm_num)] at h
    exact (hμ _).ne' h.symm
  change (∫⁻ A, ENNReal.ofReal (kernelProjectedGram (openKernelFullResidual v (shiftedBandMatrix A z)) i.1 o)
    ∂openMatrixLaw W ℓ) = ENNReal.ofReal ((∑ b, μ b)/μ i.1) * ∫⁻ A, f A ∂openMatrixLaw W ℓ
  rw [← lintegral_const_mul _ hf]
  apply lintegral_congr_ae
  filter_upwards [ae_openKernelFullResidual_mulVec_eq_zero z v hB] with A hA
  rw [kernelProjectedGram_eq_anchoredRowCofactors _ v hA i hi o ho,
    directionLengthSq_alignedVector _ _ (fun b ↦ (hμ b).le),
    show ‖v i‖^2 = μ i.1 from norm_alignedVector_coord_sq i.2 μ i.1 (hμ _).le,
    ENNReal.ofReal_mul (div_nonneg (Finset.sum_nonneg fun b _ ↦ (hμ b).le) (hμ _).le)]

end NHBandPoisson
