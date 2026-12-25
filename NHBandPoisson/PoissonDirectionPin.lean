module

public import NHBandPoisson.PoissonDirectionNull

/-! Split the pin column from the independent Gaussian array. Changing this
column into the affine coordinates of the null line contributes the squared
modulus of the deleted minor. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

open scoped ComplexConjugate NNReal

variable {J : Type*} [Fintype J] [DecidableEq J] {p : J} {W : ℕ}


instance (I : Type*) [Fintype I] : IsProbabilityMeasure (directionGaussian I) := by
  unfold directionGaussian
  infer_instance

abbrev directionArrayLaw (p : J) :=
  circularGaussianRowArrayLaw (RowOffPin p) J (1/2)

abbrev directionSquareLaw (p : J) :=
  circularGaussianRowArrayLaw (RowOffPin p) (RowOffPin p) (1/2)

def directionJoin (p : J) (t : DirectionSquare p × (RowOffPin p → ℂ)) : DirectionArray p :=
  fun i ↦ insertPinnedRow p (t.1 i,t.2 i)

theorem directionJoin_law (p : J) :
    MeasurePreserving (directionJoin p)
      ((directionSquareLaw p).prod (directionGaussian (RowOffPin p))) (directionArrayLaw p) := by
  let ρ := directionGaussian (RowOffPin p)
  let μ := circularGaussian (1/2)
  have h : MeasurePreserving (insertPinnedRow p) (ρ.prod μ) (directionGaussian J) :=
    ⟨(continuous_insertPinnedRow p).measurable,map_prod_insertPinnedRow (1/2) p⟩
  have he := measurePreserving_arrowProdEquivProdArrow (RowOffPin p → ℂ) ℂ (RowOffPin p)
    (fun _ ↦ ρ) (fun _ ↦ μ)
  exact (measurePreserving_pi _ _ (fun _ : RowOffPin p ↦ h)).comp (he.symm _)

omit [Fintype J] in
theorem directionMinor_join (p : J) (Y : DirectionSquare p) (u : RowOffPin p → ℂ) :
    directionMinor (directionJoin p (Y,u)) = Y := by
  ext i j
  simp [directionMinor,directionJoin,insertPinnedRow,j.property]

omit [Fintype J] in
theorem directionPin_join (p : J) (Y : DirectionSquare p) (u : RowOffPin p → ℂ) :
    (directionJoin p (Y,u)).col p = u := by
  funext i
  simp [directionJoin,insertPinnedRow,Matrix.col]

omit [Fintype J] [DecidableEq J] in
theorem directionMinor_add (Z M : DirectionArray p) :
    directionMinor (Z+M) = directionMinor Z + directionMinor M := rfl

theorem ae_directionMinor (M : DirectionArray p) :
    ∀ᵐ Z ∂directionArrayLaw p, (directionMinor (Z+M)).det ≠ 0 := by
  rw [← (directionJoin_law p).map_eq]
  have hs : MeasurableSet {Z | (directionMinor (Z+M)).det ≠ 0} :=
    (((continuous_directionMinor p).comp (continuous_id.add continuous_const)).matrix_det.measurable)
      (measurableSet_singleton (0:ℂ)).compl
  apply (ae_map_iff (directionJoin_law p).measurable.aemeasurable hs).mpr
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae
    (ae_directionSquare_shift (directionMinor M))] with t ht
  rw [directionMinor_add,directionMinor_join]
  exact ht

def directionPinDensity {I : Type*} [Fintype I] (u : I → ℂ) :=
  ∏ i, circularGaussianDensity (1/2) (u i)

theorem measurable_directionPinDensity {I : Type*} [Fintype I] :
    Measurable (directionPinDensity (I:=I)) :=
  Finset.measurable_fun_prod _ fun i _ ↦
    (measurable_circularGaussianDensity _).comp (measurable_pi_apply i)

theorem directionGaussian_density (I : Type*) [Fintype I] :
    directionGaussian I = volume.withDensity directionPinDensity := by
  have hσ : (1/2 : ℝ≥0) ≠ 0 := by norm_num
  have hfin (_ : I) : IsFiniteMeasure
      ((volume : Measure ℂ).withDensity (circularGaussianDensity (1/2))) := by
    rw [← circularGaussian_eq_withDensity hσ]
    infer_instance
  unfold directionGaussian
  simp_rw [circularGaussian_eq_withDensity hσ]
  exact pi_eq_withDensity_prod (fun _ : I ↦ circularGaussianDensity _) (fun _ ↦
    measurable_circularGaussianDensity _) hfin

theorem directionPin_change {I : Type*} [Fintype I] [DecidableEq I]
    (K : Matrix I I ℂ) (hK : K.det ≠ 0) (r : I → ℂ)
    {f : (I → ℂ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ u, f (K⁻¹ *ᵥ (-(u+r))) ∂directionGaussian I) =
      ∫⁻ x, directionPinDensity (-r - K *ᵥ x) * ENNReal.ofReal (‖K.det‖^2) * f x := by
  let H (u : I → ℂ) := f (K⁻¹ *ᵥ (-(u+r)))
  have hm : Measurable H := hf.comp (continuous_const.matrix_mulVec
    ((continuous_id.add continuous_const).neg)).measurable
  let G (u : I → ℂ) := directionPinDensity u * H u
  have hg : Measurable G := measurable_directionPinDensity.mul hm
  change (∫⁻ u,H u ∂directionGaussian I) = _
  rw [directionGaussian_density,lintegral_withDensity_eq_lintegral_mul _
    measurable_directionPinDensity hm]
  change (∫⁻ u,G u) = _
  rw [← lintegral_sub_left_eq_self G (-r),
    lintegral_complexMatrix_mulVec (F := fun y ↦ G (-r-y)) K hK ((hg.comp (measurable_const.sub measurable_id)) :
      Measurable (fun y ↦ G (-r-y))),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  have he : -(-r - K *ᵥ x + r) = K *ᵥ x := by abel
  unfold G H
  rw [he,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hK),
    Matrix.one_mulVec,mul_left_comm,← mul_assoc]

end NHBandPoisson

