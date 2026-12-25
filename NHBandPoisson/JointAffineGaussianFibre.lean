module

public import NHBandPoisson.JointChartKernelCoordinates

/-! At fixed affine lines and spectral parameter, integrate the
actual Gaussian chart over its free supported entries. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Elementwise ENNReal NNReal

namespace NHBandPoisson

variable {n : ℕ}

theorem jointGaussianEntriesDensity_eq_energy (W : ℕ) (hW : 0<W)
    (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S] (v : JointSupportedEntry S → ℂ) :
    jointGaussianEntriesDensity W S v=
      ENNReal.ofReal ((3*(W:ℝ)/Real.pi)^Fintype.card (JointSupportedEntry S))*
        ENNReal.ofReal (Real.exp (-(3*(W:ℝ))*directionLengthSq v)) := by
  unfold jointGaussianEntriesDensity directionLengthSq
  simp_rw [entryDensity_eq_radial hW]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity),Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,← Real.exp_sum,← Finset.mul_sum,ENNReal.ofReal_mul (by positivity)]

theorem jointMatrixOfEntries_add_spectralDiagonal (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j)
    (v : JointSupportedEntry S → ℂ) (z : ℂ) :
    jointMatrixOfEntries S (v+jointSpectralDiagonalEntries S z)=jointMatrixOfEntries S v+z • 1 := by
  ext i j
  by_cases hij : i=j
  · subst j
    have h : S i i := hS i i (Or.inl rfl)
    simp [jointMatrixOfEntries,h,jointSpectralDiagonalEntries]
  · by_cases h : S i j <;>
      simp [jointMatrixOfEntries,h,jointSpectralDiagonalEntries,Matrix.one_apply,hij]

noncomputable def jointAffineSpectralNumerator (Y : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) : ℝ :=
  ‖Y.charpoly.coeff 1‖^2*‖(Y.submatrix Fin.castSucc Fin.castSucc).det‖^2

theorem jointAffineSpectralNumerator_nonneg (Y : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    0≤jointAffineSpectralNumerator Y := mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem measurable_jointAffineSpectralNumerator :
    Measurable (jointAffineSpectralNumerator (n:=n)) := by
  apply (continuous_charpoly_coeff 1).measurable.norm.pow_const 2 |>.mul
  have hSub : Continuous (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ ↦
      A.submatrix Fin.castSucc Fin.castSucc) := by
    apply continuous_matrix
    intro i j
    exact continuous_id.matrix_elem _ _
  exact hSub.matrix_det.measurable.norm.pow_const 2

theorem jointSquareSpectralJacobian_separated (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j)
    (z : ℂ) (l r : Fin n → ℂ) (hl : ∀ j,l j≠0) (hr : ∀ j,r j≠0)
    (f : JointOffPivotEntry S → ℂ) :
    let u := (jointSeparatedCoordinatesEquiv S hS).symm ((z,l),(r,f))
    let B := jointConstraintGraphMatrix S hS (jointChartLine l) (jointChartLine r)
    |(fderiv ℝ (jointSquareEigenpairChart S hS) u).det|=
      jointAffineSpectralNumerator (jointMatrixOfEntries S (B*ᵥf))/
        ‖LinearMap.det (jointPathPivotAction (jointChartLine l) (jointChartLine r)
          (jointChartLine_nonzero hl) (jointChartLine_nonzero hr)).toLinearMap‖^2 := by
  intro u B
  have hp : jointChartParametersOfEntry S hS u=(l,r,z,f) :=
    jointChartParametersOfEntry_separated S hS ((z,l),(r,f))
  have hu : u∈jointSquareChartNonzeroDomain S hS := by
    change jointChartParametersOfEntry S hS u∈jointSupportedNonzeroDomain S
    rw [hp]
    exact ⟨hl,hr⟩
  have hMatrix : jointSquareShiftedMatrix S hS u=jointMatrixOfEntries S (B*ᵥf) := by
    unfold jointSquareShiftedMatrix jointSquareSpectralParameter
    rw [hp,jointSquareEigenpairChart_eq_kernel_plus_diagonal S hS z l r hl hr f,
      jointMatrixOfEntries_add_spectralDiagonal S hS,add_sub_cancel_right]
  have hx : jointSplitChartEntryEquiv S hS u=((Fin.snoc (α := fun _ : Fin (n+1) ↦ ℂ) l z,r),f) := by
    change jointSplitChartPack S (jointChartParametersOfEntry S hS u)=_
    rw [hp]
    rfl
  rw [abs_det_fderiv_jointSquareEigenpairChart S hS hu,← jointSquareShiftedMatrix_eq_split,hMatrix]
  simp only [jointAffineSpectralNumerator,hx,Fin.snoc_castSucc,Function.comp_def]

set_option maxHeartbeats 2200000 in
theorem lintegral_jointAffineGaussianFibre (W : ℕ) (hW : 0<W)
    (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j)
    (z : ℂ) (l r : Fin n → ℂ) (hl : ∀ j,l j≠0) (hr : ∀ j,r j≠0)
    {F : (JointSupportedEntry S → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    let g (f : JointOffPivotEntry S → ℂ) := (jointSeparatedCoordinatesEquiv S hS).symm ((z,l),(r,f))
    let C := jointSquareEigenpairChart S hS
    let T := jointTrimmedConstraintMatrix S (jointChartLine l) (jointChartLine r)
    let B := jointConstraintGraphMatrix S hS (jointChartLine l) (jointChartLine r)
    let P := kernelCoordinateProjection B
    let s := jointSpectralDiagonalEntries S z
    ENNReal.ofReal (T*Tᴴ).det.re*(∫⁻ f,
      ENNReal.ofReal |(fderiv ℝ C (g f)).det| *
        (jointGaussianEntriesDensity W S (C (g f))*F (B*ᵥf)))=
      ENNReal.ofReal ((3*(W:ℝ)/Real.pi)^Fintype.card (JointSupportedEntry S))*
      (ENNReal.ofReal (Real.exp (-(3*(W:ℝ))*directionLengthSq (s-P*ᵥs)))*
        (ENNReal.ofReal ((Real.pi/(3*(W:ℝ)))^Fintype.card (JointOffPivotEntry S))*
          ∫⁻ x, ENNReal.ofReal (jointAffineSpectralNumerator (jointMatrixOfEntries S (P*ᵥ(x-s))))*
            F (P*ᵥ(x-s)) ∂Measure.pi (fun _ : JointSupportedEntry S ↦ entryLaw W))) := by
  intro g C T B P s
  let σ : ℝ≥0 := (6*(W:ℝ≥0))⁻¹
  let D := ENNReal.ofReal ((3*(W:ℝ)/Real.pi)^Fintype.card (JointSupportedEntry S))
  let M := ENNReal.ofReal (T*Tᴴ).det.re
  let L := jointChartLine l
  let R := jointChartLine r
  let U := jointPathPivotAction L R (jointChartLine_nonzero hl) (jointChartLine_nonzero hr)
  let a := ‖LinearMap.det U.toLinearMap‖^2
  let N (v : JointSupportedEntry S → ℂ) := ENNReal.ofReal (jointAffineSpectralNumerator (jointMatrixOfEntries S v))*F v
  let E (v : JointSupportedEntry S → ℂ) := ENNReal.ofReal (Real.exp (-(3*(W:ℝ))*directionLengthSq (v+s)))
  have hσ : 0<σ := by unfold σ; positivity
  have ha : 0<a := sq_pos_of_pos (norm_pos_iff.mpr (isUnit_iff_ne_zero.mp (LinearEquiv.isUnit_det' U)))
  have hN : Measurable N :=
    (ENNReal.measurable_ofReal.comp (measurable_jointAffineSpectralNumerator.comp
      (continuous_jointMatrixOfEntries S).measurable)).mul hF
  have hE : Measurable E :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((continuous_directionLengthSq.measurable.comp (measurable_id.add_const s)).const_mul _))
  have hTerm (f : JointOffPivotEntry S → ℂ) :
      ENNReal.ofReal |(fderiv ℝ C (g f)).det| *
        (jointGaussianEntriesDensity W S (C (g f))*F (B*ᵥf))=
        (D*(ENNReal.ofReal a)⁻¹)*(E (B*ᵥf)*N (B*ᵥf)) := by
    have hC : C (g f)=B*ᵥf+s :=
      jointSquareEigenpairChart_eq_kernel_plus_diagonal S hS z l r hl hr f
    rw [jointSquareSpectralJacobian_separated S hS z l r hl hr f,hC,
      jointGaussianEntriesDensity_eq_energy W hW S,ENNReal.ofReal_div_of_pos ha]
    change _=_
    unfold E N D
    rw [div_eq_mul_inv]
    ac_rfl
  have hTwice : 2*(σ:ℝ)=(3*(W:ℝ))⁻¹ := by
    unfold σ
    norm_num [NNReal.coe_inv,NNReal.coe_mul]
    have hw : (W:ℝ)≠0 := by exact_mod_cast hW.ne'
    field_simp
    ring
  have hDens (t : ℝ) : -t/(2*(σ:ℝ))=-(3*(W:ℝ))*t := by rw [hTwice]; simp [div_eq_mul_inv]; ring
  have hVol : 2*Real.pi*(σ:ℝ)=Real.pi/(3*(W:ℝ)) := by
    rw [show 2*Real.pi*(σ:ℝ)=(2*(σ:ℝ))*Real.pi by ring,hTwice]
    ring
  have hFibre := lintegral_jointKernelGaussian_coarea hσ S hS L R
    (jointChartLine_nonzero hl) (jointChartLine_nonzero hr) s hN
  simp only [hDens,hVol,← entryLaw_eq_circularGaussian] at hFibre
  change M*(∫⁻ f,E (B*ᵥf)*N (B*ᵥf))=ENNReal.ofReal a*_ at hFibre
  change M*(∫⁻ f, _)=D*_
  rw [lintegral_congr hTerm]
  have hM : Measurable (fun f : JointOffPivotEntry S → ℂ ↦ E (B*ᵥf)*N (B*ᵥf)) :=
    (hE.mul hN).comp (continuous_const.matrix_mulVec continuous_id).measurable
  rw [lintegral_const_mul _ hM]
  calc
    _=(D*(ENNReal.ofReal a)⁻¹)*(M*(∫⁻ f,E (B*ᵥf)*N (B*ᵥf))) := by ac_rfl
    _=_ := by
      rw [hFibre, mul_assoc,← mul_assoc (ENNReal.ofReal a)⁻¹,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top,one_mul]
      rfl

end NHBandPoisson
