module

public import NHBandPoisson.OpenKernelHomogeneity
public import NHBandPoisson.UnitaryDirection
public import NHBandPoisson.KernelPinnedGram
public import NHBandPoisson.OpenKernelProjectedRegression
public import NHBandPoisson.AlignedJacobian

/-! The open-chain kernel density after replacing chart volume by
unitary-invariant Gaussian projective volume. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem measurable_openKernelFullResidual_joint :
    Measurable (fun p : BandVector W ℓ × BandMatrix W ℓ ↦ openKernelFullResidual p.1 p.2) := by
  apply measurable_pi_iff.mpr
  intro r
  have ha : Measurable (fun v : BandVector W ℓ ↦ openKernelInput v r.1) := by
    apply measurable_pi_iff.mpr
    intro j
    unfold openKernelInput
    split
    · exact measurable_pi_apply j
    · exact measurable_const
  let T (p : BandVector W ℓ × BandMatrix W ℓ) := (openKernelInput p.1 r.1,(0 : ℂ),p.2 r)
  have hT : Measurable T :=
    (ha.comp measurable_fst).prodMk (measurable_const.prodMk ((measurable_pi_apply r).comp measurable_snd))
  have he : (fun p : BandVector W ℓ × BandMatrix W ℓ ↦ openKernelFullResidual p.1 p.2 r) =
      (fun u : BandVector W ℓ × ℂ × BandVector W ℓ ↦ gaussianRowAtAction u.1 u.2.1 u.2.2) ∘ T := by
    funext p
    change gaussianRowResidual (openKernelInput p.1 r.1) (p.2 r) =
      gaussianRowAtAction (openKernelInput p.1 r.1) 0 (p.2 r)
    funext j
    simp [gaussianRowAtAction, gaussianRowLift]
  rw [he]
  exact measurable_gaussianRowAtAction_joint.comp hT

noncomputable def openKernelRetainedGram (z : ℂ) (i : Site W ℓ) (v : BandVector W ℓ)
    (A : BandMatrix W ℓ) : ℝ :=
  let C := (openKernelFullResidual v (shiftedBandMatrix A z)).submatrix
    (Subtype.val : DeletedSite i → Site W ℓ) id
  (C * Cᴴ).det.re

theorem measurable_openKernelRetainedGram_joint (z : ℂ) (i : Site W ℓ) :
    Measurable (fun p : BandVector W ℓ × BandMatrix W ℓ ↦ openKernelRetainedGram z i p.1 p.2) := by
  let V := BandVector W ℓ × BandMatrix W ℓ
  let M := Matrix (DeletedSite i) (Site W ℓ) ℂ
  let R (p : V) := openKernelFullResidual p.1 (shiftedBandMatrix p.2 z)
  let C (p : V) : M := (R p).submatrix Subtype.val id
  have hR : Measurable R := by
    change Measurable ((fun p : V ↦ openKernelFullResidual p.1 p.2) ∘
      (fun p : V ↦ (p.1,shiftedBandMatrix p.2 z)))
    exact measurable_openKernelFullResidual_joint.comp (measurable_fst.prodMk
      ((continuous_shiftedBandMatrix z).measurable.comp measurable_snd))
  have hC : Measurable C := (continuous_id.matrix_submatrix Subtype.val id).measurable.comp hR
  have hF : Continuous (fun C : M ↦ (C * Cᴴ).det.re) := by
    apply Complex.continuous_re.comp
    apply Continuous.matrix_det
    have hct : Continuous (fun C : M ↦ Cᴴ) := by
      apply continuous_matrix
      intro j r
      change Continuous (fun C : M ↦ star (C r j))
      exact Complex.continuous_conj.comp ((continuous_apply j).comp (continuous_apply r))
    exact continuous_id.matrix_mul hct
  exact hF.measurable.comp hC

noncomputable def openKernelGramWeight (z : ℂ) (i : Site W ℓ) (v : BandVector W ℓ) : ℝ≥0∞ :=
  ∫⁻ A, ENNReal.ofReal (openKernelRetainedGram z i v A) ∂openMatrixLaw W ℓ

theorem measurable_openKernelGramWeight (z : ℂ) (i : Site W ℓ) :
    Measurable (openKernelGramWeight z i) :=
  (ENNReal.measurable_ofReal.comp (measurable_openKernelRetainedGram_joint z i)).lintegral_prod_right'

/-- The constraint density times the retained Gram expectation and the
homogeneous correction for the projective reference measure. -/
noncomputable def openKernelProjectiveWeight (z : ℂ) (i : Site W ℓ) (v : BandVector W ℓ) : ℝ≥0∞ :=
  ENNReal.ofReal ((directionLengthSq v)^Fintype.card (DeletedSite i)) *
    openKernelRawActionDensity z i v * openKernelGramWeight z i v

theorem measurable_openKernelProjectiveWeight (z : ℂ) (i : Site W ℓ) :
    Measurable (openKernelProjectiveWeight z i) := by
  unfold openKernelProjectiveWeight
  exact ((ENNReal.measurable_ofReal.comp (continuous_directionLengthSq.pow _).measurable).mul
    (measurable_openKernelRawActionDensity z i)).mul (measurable_openKernelGramWeight z i)

theorem openKernelProjectiveWeight_smul (hW : 0 < W) (z : ℂ) (i : Site W ℓ)
    {c : ℂ} (hc : c ≠ 0) (v : BandVector W ℓ)
    (hv : ∀ r : DeletedSite i, ∃ j : OpenKernelActive r.val, v j.val ≠ 0) :
    openKernelProjectiveWeight z i (c • v) = openKernelProjectiveWeight z i v := by
  have hg : openKernelGramWeight z i (c • v) = openKernelGramWeight z i v := by
    unfold openKernelGramWeight openKernelRetainedGram
    simp_rw [openKernelFullResidual_smul_input hc]
  unfold openKernelProjectiveWeight
  rw [hg, openKernelRawActionDensity_smul hW z i hc v hv, directionLengthSq_smul, mul_pow,
    ENNReal.ofReal_mul (pow_nonneg (sq_nonneg _) _)]
  have hN : (‖c‖^2)^Fintype.card (DeletedSite i) * (‖c‖^2)⁻¹^Fintype.card (DeletedSite i) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (sq_pos_of_pos (norm_pos_iff.mpr hc)).ne', one_pow]
  let P := ENNReal.ofReal ((‖c‖^2)^Fintype.card (DeletedSite i))
  let Q := ENNReal.ofReal ((‖c‖^2)⁻¹^Fintype.card (DeletedSite i))
  have hPQ : P * Q = 1 := by
    dsimp only [P,Q]
    rw [← ENNReal.ofReal_mul (pow_nonneg (sq_nonneg _) _), hN, ENNReal.ofReal_one]
  calc
    _ = (P * Q) * (ENNReal.ofReal ((directionLengthSq v)^Fintype.card (DeletedSite i)) *
        openKernelRawActionDensity z i v * openKernelGramWeight z i v) := by
      change P * _ * (Q * _) * _ = _
      ac_rfl
    _ = _ := by rw [hPQ,one_mul]

end NHBandPoisson
