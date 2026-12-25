module

public import NHBandPoisson.GaussianRowSpectralChart
public import NHBandPoisson.PointwiseGaussianRow

/-! Measurability of diagonal spectral marks and the conditional Gaussian row. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem continuous_eval_charpoly_joint {I : Type*} [Fintype I] [DecidableEq I] :
    Continuous (fun p : Matrix I I ℂ × ℂ ↦ p.1.charpoly.eval p.2) := by
  have h (A : Matrix I I ℂ) := Nat.lt_succ_of_le (Matrix.charpoly_natDegree_eq_dim A).le
  simp_rw [Polynomial.eval_eq_sum_range' (h _)]
  exact continuous_finsetSum _ fun k _ ↦
    ((continuous_charpoly_coeff k).comp continuous_fst).mul (continuous_snd.pow _)

theorem continuous_eval_charpoly_derivative_joint {I : Type*} [Fintype I] [DecidableEq I] :
    Continuous (fun p : Matrix I I ℂ × ℂ ↦ p.1.charpoly.derivative.eval p.2) := by
  have h (A : Matrix I I ℂ) : A.charpoly.derivative.natDegree < Fintype.card I + 1 := by
    rw [← Matrix.charpoly_natDegree_eq_dim A]
    exact Nat.lt_succ_of_le ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le ..))
  simp_rw [Polynomial.eval_eq_sum_range' (h _), Polynomial.coeff_derivative]
  exact continuous_finsetSum _ fun k _ ↦
    (((continuous_charpoly_coeff (k+1)).comp continuous_fst).mul continuous_const).mul (continuous_snd.pow _)

theorem continuous_principalMinor_spectral_joint (i : Site W ℓ) :
    Continuous (fun p : BandMatrix W ℓ × ℂ ↦ (principalMinor p.1 i).charpoly.eval p.2) :=
  continuous_eval_charpoly_joint.comp
    ((continuous_fst.matrix_submatrix Subtype.val Subtype.val).prodMk continuous_snd)

theorem measurable_pinDiagonalResidueWeight_spectral (i : Site W ℓ) :
    Measurable (fun p : BandMatrix W ℓ × ℂ ↦ pinDiagonalResidueWeight p.1 i p.2) :=
  (((continuous_principalMinor_spectral_joint i).measurable.div
    continuous_eval_charpoly_derivative_joint.measurable).norm.pow_const 2)

theorem measurable_pinSpectralParameter_spectral (i : Site W ℓ) :
    Measurable (fun p : BandMatrix W ℓ × ℂ ↦ pinSpectralParameter p.1 i p.2) :=
  continuous_eval_charpoly_joint.measurable.div (continuous_principalMinor_spectral_joint i).measurable

theorem continuous_addPinDiagonal_joint (i : Site W ℓ) :
    Continuous (fun p : BandMatrix W ℓ × ℂ ↦ addPinDiagonal p.1 i p.2) := by
  have h : Continuous (fun d : ℂ ↦ Matrix.single i i d) := by
    have he : addPinDiagonal (0 : BandMatrix W ℓ) i = Matrix.single i i := by
      funext d
      simp only [addPinDiagonal, zero_add]
    rw [← he]
    exact continuous_addPinDiagonal _ _
  exact continuous_fst.add (h.comp continuous_snd)

theorem ae_shiftedPrincipalMinor_det_ne_zero_volume (A : BandMatrix W ℓ) (i : Site W ℓ) :
    ∀ᵐ z : ℂ ∂volume, (principalMinor (shiftedBandMatrix A z) i).det ≠ 0 := by
  have hfin := Polynomial.finite_setOfPred_isRoot (principalMinor A i).charpoly_monic.ne_zero
  have hAE : ∀ᵐ z : ℂ ∂volume, (principalMinor A i).charpoly.eval z ≠ 0 := by
    rw [ae_iff]
    simpa only [not_ne_iff, Polynomial.IsRoot] using hfin.measure_zero (volume : Measure ℂ)
  filter_upwards [hAE] with z hz
  exact (eval_principalMinor_charpoly_ne_zero_iff A i z).mp hz

variable {J : Type*} [Fintype J]

theorem continuous_addGaussianRow_joint (i : Site W ℓ) (e : J ↪ Site W ℓ) :
    Continuous (fun p : BandMatrix W ℓ × (J → ℂ) ↦ addGaussianRow p.1 i e p.2) := by
  unfold addGaussianRow
  apply continuous_fst.add
  apply continuous_finsetSum
  intro j _
  apply continuous_matrix
  intro r k
  by_cases h : i = r ∧ e j = k
  · obtain ⟨rfl,rfl⟩ := h
    simp only [Matrix.single_apply_same]
    exact (continuous_apply j).comp continuous_snd
  · simp only [Matrix.single_apply_of_ne _ _ _ _ _ h]
    exact continuous_const

theorem continuous_gaussianRowActionVariance (σ : ℝ≥0) :
    Continuous (gaussianRowActionVariance σ : (J → ℂ) → ℝ≥0) := by
  unfold gaussianRowActionVariance
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul ((continuous_apply j).nnnorm.pow _)

theorem continuous_gaussianRowAction_joint :
    Continuous (fun p : (J → ℂ) × (J → ℂ) ↦ gaussianRowAction p.1 p.2) := by
  unfold gaussianRowAction
  exact continuous_finsetSum _ fun j _ ↦
    ((continuous_apply j).comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)

theorem measurable_gaussianRowLift_joint :
    Measurable (fun p : (J → ℂ) × ℂ ↦ gaussianRowLift p.1 p.2) := by
  apply measurable_pi_iff.mpr
  intro j
  have hN : Continuous (fun a : J → ℂ ↦ ((∑ k, ‖a k‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_finsetSum _ fun k _ ↦ (continuous_apply k).norm.pow _)
  exact ((((Complex.continuous_conj.comp (continuous_apply j)).comp continuous_fst).measurable.div
    (hN.measurable.comp measurable_fst)).mul measurable_snd)

theorem measurable_gaussianRowAtAction_joint :
    Measurable (fun p : (J → ℂ) × ℂ × (J → ℂ) ↦ gaussianRowAtAction p.1 p.2.1 p.2.2) := by
  have hA : Measurable (fun p : (J → ℂ) × ℂ × (J → ℂ) ↦ gaussianRowAction p.1 p.2.2) :=
    continuous_gaussianRowAction_joint.measurable.comp (measurable_fst.prodMk measurable_snd.snd)
  unfold gaussianRowAtAction gaussianRowResidual
  exact (measurable_snd.snd.sub (measurable_gaussianRowLift_joint.comp (measurable_fst.prodMk hA))).add
    (measurable_gaussianRowLift_joint.comp (measurable_fst.prodMk measurable_snd.fst))

theorem ofReal_twiceVariance_mul_circularGaussianDensity {σ : ℝ≥0}
    (hσ : 0 < σ) (z : ℂ) :
    ENNReal.ofReal (2 * (σ : ℝ)) * circularGaussianDensity σ z =
      ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / (2 * (σ : ℝ))) / Real.pi) := by
  rw [circularGaussianDensity_eq_radial hσ, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hσ' : (σ : ℝ) ≠ 0 := by positivity
  field_simp [hσ', Real.pi_ne_zero]

end NHBandPoisson
