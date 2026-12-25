module

public import NHBandPoisson.ContinuousMomentTruncation
public import NHBandPoisson.OpenGapPointwiseContraction

/-! Continuity in the deterministic spectral parameter follows by
truncating the inverse moment and using its uniform larger moment. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {W n : ℕ}

theorem continuous_matrixSquareMass {I J : Type*} [Fintype I] [Fintype J] :
    Continuous (matrixSquareMass (I := I) (J := J)) := by
  unfold matrixSquareMass
  exact continuous_finsetSum _ (fun j _ ↦ continuous_finsetSum _ fun i _ ↦
    (continuous_id.matrix_elem i j).norm.pow 2)

theorem continuousAt_openEndpointSquareMass {A : BandMatrix W (n+1)} {z : ℂ}
    (hA : (shiftedBandMatrix A z).det≠0) : ContinuousAt (fun w ↦ openEndpointSquareMass w A) z := by
  let T (w : ℂ) := shiftedBandMatrix A w
  have hT : Continuous T := continuous_const.sub (continuous_id.smul continuous_const)
  have hInv : ContinuousAt (fun w ↦ (T w)⁻¹) z := by
    apply (continuousAt_matrix_inv (T z) ?_).comp hT.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hA
  have hE : Continuous (fun A : BandMatrix W (n+1) ↦ extractBlock A 0 (Fin.last n)) :=
    continuous_id.matrix_submatrix (fun i : Fin W ↦ ((0 : Fin (n+1)),i))
      (fun j : Fin W ↦ (Fin.last n,j))
  exact (continuous_matrixSquareMass.comp hE).continuousAt.comp hInv

theorem integrable_openEndpointSquareMass_power (hW : 0<W) (z : ℂ) {p : ℝ} (hp : 0<p) (hp' : p<1) :
    Integrable (fun A : BandMatrix W (n+1) ↦ (openEndpointSquareMass z A)^p) (openMatrixLaw W (n+1)) := by
  have hF := (measurable_realRpow_const p).comp (measurable_openEndpointSquareMass W n z)
  refine ⟨hF.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  change (∫⁻ A, ENNReal.ofReal ‖(openEndpointSquareMass z A)^p‖ ∂openMatrixLaw W (n+1))<⊤
  have hNorm (A : BandMatrix W (n+1)) :
      ‖(openEndpointSquareMass z A)^p‖ = (openEndpointSquareMass z A)^p :=
    Real.norm_of_nonneg (Real.rpow_nonneg (matrixSquareMass_nonneg _) _)
  simp_rw [hNorm]
  rw [← openEndpointMoment_eq_squareMass]
  exact openEndpointMoment_lt_top hW z hp hp' n

theorem integral_openEndpointSquareMass_power (W n : ℕ) (z : ℂ) (p : ℝ) :
    (∫ A, (openEndpointSquareMass z A)^p ∂openMatrixLaw W (n+1)) =
      (openEndpointMoment W (n+1) (by omega) z p).toReal := by
  rw [openEndpointMoment_eq_squareMass]
  exact integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun A ↦ Real.rpow_nonneg (matrixSquareMass_nonneg _) _)
    ((measurable_realRpow_const p).comp (measurable_openEndpointSquareMass W n z)).aestronglyMeasurable

theorem continuous_openEndpointMoment_toReal (hW : 0<W) (n : ℕ) {p : ℝ} (hp : 0<p) (hp' : p≤3/8) :
    Continuous (fun z : ℂ ↦ (openEndpointMoment W (n+1) (by omega) z p).toReal) := by
  let F (z : ℂ) (A : BandMatrix W (n+1)) := (openEndpointSquareMass z A)^p
  let D := gaussianDiagonalInverseBound W W (2*p)
  let C := D*(D*ENNReal.ofReal (2*(W : ℝ)))^n
  have hD : D<⊤ := ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top
  have hC : C<⊤ := ENNReal.mul_lt_top hD (ENNReal.pow_lt_top (ENNReal.mul_lt_top hD ENNReal.ofReal_lt_top))
  have h2p : 0<2*p := by positivity
  have h2p' : 2*p<1 := by linarith
  have hSq (z : ℂ) (A : BandMatrix W (n+1)) : (F z A)^2=(openEndpointSquareMass z A)^(2*p) := by
    unfold F
    have hA : 0 ≤ openEndpointSquareMass z A := matrixSquareMass_nonneg _
    simpa only [Nat.cast_ofNat, mul_comm p 2] using (Real.rpow_mul_natCast hA p 2).symm
  have he : (fun z : ℂ ↦ (openEndpointMoment W (n+1) (by omega) z p).toReal) =
      (fun z ↦ ∫ A, F z A ∂openMatrixLaw W (n+1)) :=
    funext fun z ↦ (integral_openEndpointSquareMass_power W n z p).symm
  rw [he]
  apply continuous_integral_of_uniform_secondMoment (openMatrixLaw W (n+1)) F
    (fun z ↦ (measurable_realRpow_const p).comp (measurable_openEndpointSquareMass W n z))
    (fun _ _ ↦ Real.rpow_nonneg (matrixSquareMass_nonneg _) _)
    (fun z ↦ integrable_openEndpointSquareMass_power hW z hp (by linarith))
    (fun z ↦ by simpa only [hSq] using integrable_openEndpointSquareMass_power (n := n) hW z h2p h2p')
    C.toReal ENNReal.toReal_nonneg
  · intro z
    simp_rw [hSq,integral_openEndpointSquareMass_power]
    exact ENNReal.toReal_mono hC.ne (openEndpointMoment_le_emptyGapLayout hW z h2p h2p' n)
  · intro z
    filter_upwards [ae_open_det_shift_submatrix_ne_zero hW (Function.Embedding.refl (Site W (n+1))) z] with A hA
    exact ((Real.continuousAt_rpow_const _ p (Or.inr hp.le)).comp (continuousAt_openEndpointSquareMass hA))

theorem continuous_openGapMoment_toReal (hW : 0<W) (n : ℕ) {p : ℝ} (hp : 0<p) (hp' : p≤3/8) :
    Continuous (fun z : ℂ ↦ ((openSmallPowerGapBase W)^p*openEndpointMoment W (n+1) (by omega) z p).toReal) := by
  simp only [ENNReal.toReal_mul]
  exact continuous_const.mul (continuous_openEndpointMoment_toReal hW n hp hp')

end NHBandPoisson
