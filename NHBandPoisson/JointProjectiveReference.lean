module

public import NHBandPoisson.JointProjectiveSpectralWeight
public import NHBandPoisson.OpenKernelProjectiveLaw

/-! Isotropic Gaussian projective volume in the two affine charts. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix ComplexConjugate ENNReal NNReal

namespace NHBandPoisson

variable {n : ℕ}

noncomputable def jointChartOffPinEquiv (n : ℕ) : Fin n ≃ RowOffPin (Fin.last n) :=
  Equiv.ofBijective (fun j ↦ ⟨j.castSucc,Fin.castSucc_ne_last j⟩) (by
    constructor
    · intro i j h
      exact Fin.castSucc_injective n (congrArg Subtype.val h)
    · intro ⟨j,hj⟩
      obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hj
      exact ⟨k,Subtype.ext (by simpa only [Fin.succAbove_last] using hk)⟩)

noncomputable def jointGaussianProjectiveCoordinates (v : Fin (n+1) → ℂ) : Fin n → ℂ :=
  fun j ↦ v j.castSucc / v (Fin.last n)

theorem measurable_jointGaussianProjectiveCoordinates :
    Measurable (jointGaussianProjectiveCoordinates (n:=n)) :=
  measurable_pi_iff.mpr (fun j ↦ (measurable_pi_apply j.castSucc).div (measurable_pi_apply (Fin.last n)))

theorem measurable_jointChartLine : Measurable (jointChartLine (n:=n)) := by
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [jointChartLine]
  · simpa only [jointChartLine,Fin.snoc_castSucc] using (measurable_pi_apply j)

theorem directionLengthSq_jointChartLine (x : Fin n → ℂ) :
    directionLengthSq (jointChartLine x)=1+∑ j,‖x j‖^2 := by
  rw [directionLengthSq,Fin.sum_univ_castSucc]
  simp [jointChartLine,add_comm]

theorem jointChartLine_jointGaussianProjectiveCoordinates (v : Fin (n+1) → ℂ)
    (hv : v (Fin.last n)≠0) :
    jointChartLine (jointGaussianProjectiveCoordinates v)=(v (Fin.last n))⁻¹ • v := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [jointChartLine,Fin.snoc_last,Pi.smul_apply,smul_eq_mul] using (inv_mul_cancel₀ hv).symm
  · simp [jointChartLine,jointGaussianProjectiveCoordinates,div_eq_mul_inv,mul_comm]

theorem lintegral_jointGaussianProjectiveCoordinates {H : (Fin n → ℂ) → ℝ≥0∞}
    (hH : Measurable H) :
    (∫⁻ v,H (jointGaussianProjectiveCoordinates v)
      ∂Measure.pi (fun _ : Fin (n+1) ↦ circularGaussian (1/2)))=
      gaussianProjectiveChartConstant n *
        ∫⁻ x, ENNReal.ofReal ((directionLengthSq (jointChartLine x))⁻¹^(n+1))*H x := by
  let e := jointChartOffPinEquiv n
  let G (y : RowOffPin (Fin.last n) → ℂ) := H (y ∘ e)
  have hG : Measurable G := hH.comp (measurable_pi_iff.mpr (fun j ↦ measurable_pi_apply (e j)))
  have h := lintegral_gaussianProjectiveCoordinate (Fin.last n) hG
  have hcard : Fintype.card (RowOffPin (Fin.last n))=n := by
    rw [← Fintype.card_congr e,Fintype.card_fin]
  change (∫⁻ v,G (gaussianProjectiveCoordinate (Fin.last n) v) ∂_)=_ at h
  have hcoord (v : Fin (n+1) → ℂ) :
      G (gaussianProjectiveCoordinate (Fin.last n) v)=H (jointGaussianProjectiveCoordinates v) := rfl
  simp_rw [hcoord,hcard] at h
  rw [h]
  congr 1
  let F (x : Fin n → ℂ) := ENNReal.ofReal ((directionLengthSq (jointChartLine x))⁻¹^(n+1))*H x
  have hF : Measurable F := (ENNReal.measurable_ofReal.comp
    (((continuous_directionLengthSq.measurable.comp measurable_jointChartLine).inv).pow_const _)).mul hH
  have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℂ) e.symm
  rw [← hmp.lintegral_comp hF]
  apply lintegral_congr
  intro y
  have hmap : (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℂ) e.symm) y=y ∘ e := by
    funext j
    simpa only [Equiv.symm_apply_apply,Function.comp_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ : Fin n ↦ ℂ) y (e j))
  rw [hmap]
  unfold F G
  rw [directionLengthSq_jointChartLine]
  have hsum : (∑ j : Fin n, ‖(y ∘ e) j‖^2)=∑ j, ‖y j‖^2 :=
    e.sum_comp (fun j ↦ ‖y j‖^2)
  rw [hsum]

theorem ae_jointGaussianProjectiveCoordinates_ne_zero :
    ∀ᵐ v ∂Measure.pi (fun _ : Fin (n+1) ↦ circularGaussian (1/2)),
      ∀ j, jointGaussianProjectiveCoordinates v j≠0 := by
  filter_upwards [ae_gaussianProjectiveAmbient_coords_ne_zero (I := Fin (n+1))] with v hv
  exact fun j ↦ div_ne_zero (hv j.castSucc) (hv (Fin.last n))

theorem normalizedGaussianDirection_smul_ne_zero {I : Type*} [Fintype I]
    {c : ℂ} (_hc : c≠0) (v : I → ℂ) :
    normalizedGaussianDirection (c • v)=((‖c‖:ℂ)⁻¹*c) • normalizedGaussianDirection v := by
  unfold normalizedGaussianDirection
  rw [directionLengthSq_smul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),mul_inv,smul_smul,smul_smul]
  push_cast
  congr 1
  ring

theorem norm_normalizedGaussianDirection_phase {c : ℂ} (hc : c≠0) :
    ‖(‖c‖:ℂ)⁻¹*c‖=1 := by
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)]

end NHBandPoisson
