module

public import NHBandPoisson.OpenKernelChartDensity
public import NHBandPoisson.OpenKernelRowConstraint
public import NHBandPoisson.ProductGaussianSlices

/-! Convert the fixed-parameter kernel density to independent row regression. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def openKernelActionDensity (z : ℂ) (i : Site W ℓ) (x : DeletedSite i → ℂ) : ℝ≥0∞ :=
  ∏ r : DeletedSite i, circularGaussianDensity
    (gaussianRowActionVariance ((6 * (W : ℝ≥0))⁻¹) (fixedKernelRowCoefficients i x r)) z

noncomputable def openKernelRegressedRows (z : ℂ) (i : Site W ℓ) (x : DeletedSite i → ℂ)
    (y : OpenKernelRetainedRows i) : OpenKernelRetainedRows i :=
  fun r ↦ gaussianRowAtAction (fixedKernelRowCoefficients i x r) z (y r)

noncomputable def openKernelDeterminantMark (z : ℂ) (i : Site W ℓ)
    (H : BandMatrix W ℓ × (DeletedSite i → ℂ) → ℝ≥0∞) (x : DeletedSite i → ℂ)
    (A : BandMatrix W ℓ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖(principalMinor (shiftedBandMatrix A z) i).det‖ ^ 2) * H (A,x)

theorem measurable_openKernelDeterminantMark (z : ℂ) (i : Site W ℓ)
    {H : BandMatrix W ℓ × (DeletedSite i → ℂ) → ℝ≥0∞} (hH : Measurable H)
    (x : DeletedSite i → ℂ) :
    Measurable (openKernelDeterminantMark z i H x) := by
  have hD : Continuous (fun A : BandMatrix W ℓ ↦ (principalMinor (shiftedBandMatrix A z) i).det) :=
    ((continuous_shiftedBandMatrix z).matrix_submatrix Subtype.val Subtype.val).matrix_det
  exact (ENNReal.measurable_ofReal.comp (hD.norm.pow 2).measurable).mul
    (hH.comp (measurable_id.prodMk measurable_const))

/-- The conditioned determinant expectation and the independent
Gaussian action density in the free kernel chart. -/
noncomputable def openKernelRegressionWeight (z : ℂ) (i : Site W ℓ)
    (H : BandMatrix W ℓ × (DeletedSite i → ℂ) → ℝ≥0∞) (x : DeletedSite i → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((∏ r, ‖x r‖ ^ 2)⁻¹) * openKernelActionDensity z i x *
    ∫⁻ t, (∫⁻ y, openKernelDeterminantMark z i H x
      (assembleOpenKernelRows i (openKernelRegressedRows z i x y) t)
      ∂Measure.pi (fun r : DeletedSite i ↦ Measure.pi (fun _ : OpenKernelActive r.val ↦ entryLaw W)))
      ∂Measure.pi (fun _ : OpenKernelActive i ↦ entryLaw W)

set_option maxHeartbeats 1200000 in
/-- The solved-diagonal construction and the product of regressed rows
give the same marked open kernel density at each chart point. -/
theorem openKernel_chartWeight_lintegral_eq_regression (hW : 0 < W) (z : ℂ) (i : Site W ℓ)
    {H : BandMatrix W ℓ × (DeletedSite i → ℂ) → ℝ≥0∞} (hH : Measurable H)
    (x : DeletedSite i → ℂ) :
    (∫⁻ b, openKernelChartWeight z i b x * H (openKernelMatrixAtChart z i b x,x)
      ∂Measure.pi (fun _ : OpenKernelOtherEntry i ↦ entryLaw W)) =
      openKernelRegressionWeight z i H x := by
  by_cases hx : ∀ r, x r ≠ 0
  swap
  · obtain ⟨r,hr⟩ := not_forall.mp hx
    have hprod : (∏ j, ‖x j‖ ^ 2) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (by simp [not_ne_iff.mp hr])
    simp [openKernelChartWeight, openKernelRegressionWeight, hprod]
  let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  let a := fixedKernelRowCoefficients i x
  let p (r : DeletedSite i) := openKernelDiagonalLabel r.val
  let u (_ : DeletedSite i) := z
  let c := ENNReal.ofReal ((∏ r, ‖x r‖ ^ 2)⁻¹)
  let w := openKernelActionDensity z i x
  let B := OpenKernelOtherEntry i → ℂ
  let X := OpenKernelOffRows i
  let Y := OpenKernelRetainedRows i
  let T := OpenKernelActive i → ℂ
  let ν := Measure.pi (fun _ : OpenKernelOtherEntry i ↦ entryLaw W)
  let μ := Measure.pi (fun r : DeletedSite i ↦ Measure.pi (fun _ : OpenKernelOffColumn r.val ↦ entryLaw W))
  let η := Measure.pi (fun r : DeletedSite i ↦ Measure.pi (fun _ : OpenKernelActive r.val ↦ entryLaw W))
  let ξ := Measure.pi (fun _ : OpenKernelActive i ↦ entryLaw W)
  let S (y : X) : Y := fun r ↦ solvedGaussianRow (a r) (p r) (u r) (y r)
  let R (y : Y) := openKernelRegressedRows z i x y
  let F (q : Y × T) := openKernelDeterminantMark z i H x (assembleOpenKernelRows i q.1 q.2)
  let d (y : X) := ∏ r, circularGaussianDensity σ (u r - gaussianOffPinAction (a r) (p r) (y r))
  let G (q : X × T) := d q.1 * F (S q.1,q.2)
  have ha (r : DeletedSite i) : a r (p r) = 1 := fixedKernelRowCoefficients_at_diag i x r (hx r)
  have hF : Measurable F := (measurable_openKernelDeterminantMark z i hH x).comp
    (continuous_assembleOpenKernelRows i).measurable
  have hS : Measurable S := measurable_pi_iff.mpr fun r ↦
    (((continuous_solvedGaussianRow (a r) (p r)).comp (continuous_const.prodMk continuous_id)).measurable.comp
      (measurable_pi_apply r))
  have hR : Measurable R := measurable_pi_iff.mpr fun r ↦
    (((continuous_gaussianRowAtAction (a r)).comp (continuous_const.prodMk continuous_id)).measurable.comp
      (measurable_pi_apply r))
  have hd : Measurable d := by
    apply Finset.measurable_fun_prod
    intro r _
    exact (measurable_circularGaussianDensity σ).comp (measurable_const.sub
      ((continuous_gaussianOffPinAction (a r) (p r)).measurable.comp (measurable_pi_apply r)))
  have hG : Measurable G := (hd.comp measurable_fst).mul
    (hF.comp ((hS.comp measurable_fst).prodMk measurable_snd))
  have hEq (b : B) : openKernelChartWeight z i b x * H (openKernelMatrixAtChart z i b x,x) =
      c * G (splitOpenKernelRows i b) := by
    let O := assembleOpenKernelOther i b
    let D := fixedKernelDiagonal O z i x
    let A := openKernelMatrixAtChart z i b x
    have hD : fixedKernelDiagonalDensity i D = d (splitOpenKernelRows i b).1 := by
      unfold fixedKernelDiagonalDensity d
      apply Finset.prod_congr rfl
      intro r _
      exact congrArg (entryDensity W) (fixedKernelDiagonal_eq_openKernelRowSolution z i b x r (hx r))
    have hM : assembleOpenKernelRows i (S (splitOpenKernelRows i b).1) (splitOpenKernelRows i b).2 = A :=
      (assembleOpenKernelSplit_fixedKernelDiagonal z i b x hx).symm
    have hB : fixedKernelMinor O z i D = principalMinor (shiftedBandMatrix A z) i :=
      fixedKernelMinor_eq_shiftedPrincipalMinor O z i D
    have hJ : ENNReal.ofReal (‖(fixedKernelMinor O z i D).det‖ ^ 2 / (∏ r, ‖x r‖ ^ 2)) =
        c * ENNReal.ofReal (‖(principalMinor (shiftedBandMatrix A z) i).det‖ ^ 2) := by
      rw [hB]
      unfold c
      rw [← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv, mul_comm]
    change (ENNReal.ofReal (‖(fixedKernelMinor O z i D).det‖ ^ 2 / (∏ r, ‖x r‖ ^ 2)) *
      fixedKernelDiagonalDensity i D) * H (A,x) = _
    rw [hJ, hD]
    dsimp only [G, F, openKernelDeterminantMark]
    rw [hM]
    ac_rfl
  rw [lintegral_congr hEq]
  have hGsplit : Measurable (fun b : B ↦ G (splitOpenKernelRows i b)) := hG.comp (splitOpenKernelRows i).measurable
  rw [lintegral_const_mul _ hGsplit, ← lintegral_map hG (splitOpenKernelRows i).measurable,
    splitOpenKernelRows_map i]
  change c * (∫⁻ q, G q ∂μ.prod ξ) = _
  rw [lintegral_prod_symm _ hG.aemeasurable]
  have hRow (t : T) : (∫⁻ y, G (y,t) ∂μ) = w * ∫⁻ y, F (R y,t) ∂η := by
    have hFt : Measurable (fun row : Y ↦ F (row,t)) := hF.comp (measurable_id.prodMk measurable_const)
    exact lintegral_pinnedGaussianRows_eq_regression hσ a p ha u hFt
  have hOuter : (∫⁻ t, (∫⁻ y, G (y,t) ∂μ) ∂ξ) =
      ∫⁻ t, w * (∫⁻ y, F (R y,t) ∂η) ∂ξ := lintegral_congr hRow
  change c * (∫⁻ t, (∫⁻ y, G (y,t) ∂μ) ∂ξ) = _
  rw [hOuter]
  have hFt : Measurable (fun q : T × Y ↦ F (R q.2,q.1)) :=
    hF.comp ((hR.comp measurable_snd).prodMk measurable_fst)
  have hI : Measurable (fun t : T ↦ ∫⁻ y, F (R y,t) ∂η) := hFt.lintegral_prod_right'
  rw [lintegral_const_mul _ hI, ← mul_assoc]
  rfl

/-- The actual fixed-parameter open kernel line law in Gaussian regression
form, for arbitrary Borel marks of the line and the matrix. -/
theorem lintegral_openPinnedKernel_regression {n : ℕ} (hW : 0 < W) (z : ℂ) (a : Fin W)
    {H : BandMatrix W (n+1) × (DeletedSite ((Fin.last n,a) : Site W (n+1)) → ℂ) → ℝ≥0∞}
    (hH : Measurable H) :
    let i : Site W (n+1) := (Fin.last n,a)
    (∫⁻ A, H (A,pinnedKernelFreeCoordinates A z i) ∂openMatrixLaw W (n+1)) =
      ∫⁻ x, openKernelRegressionWeight z i H x := by
  refine (lintegral_openPinnedKernel_chartDensity hW z a hH).trans (lintegral_congr ?_)
  intro x
  exact openKernel_chartWeight_lintegral_eq_regression hW z (Fin.last n,a) hH x

end NHBandPoisson
