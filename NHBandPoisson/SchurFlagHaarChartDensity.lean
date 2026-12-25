module

public import NHBandPoisson.SchurFlagFrameColumnSplit
public import NHBandPoisson.SchurFlagSupportLaw

/-! The affine Haar density obtained by integrating the Gaussian upper columns. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped Matrix.Norms.Elementwise NNReal ENNReal BigOperators

namespace NHBandPoisson

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "E" => SchurFlagChartCoordinates k m
local notation "F" => SchurFlagFrameCoords k m
local notation "P" => SchurFlagPrefixColumns k

def schurFlagHaarChartDensity (u : F) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.pi⁻¹ ^ Fintype.card (SchurFlagChartIndex k m)) *
    ∫⁻ t : P, ∏ j : Fin k, schurFlagColumnIntegral (schurFlagFrameOfCoords u) j (t j)

private theorem directionLengthSq_schurFlagChartReadout (M : Matrix R (Fin k) ℂ) :
    directionLengthSq (schurFlagChartReadout k m M) =
      ∑ j : Fin k, directionLengthSq (fun r ↦ M r j) := by
  let e := schurFlagChartEntryEquiv k m
  change (∑ a : SchurFlagChartIndex k m, ‖M (e a).1 (e a).2‖ ^ 2) = _
  rw [e.sum_comp (fun a ↦ ‖M a.1 a.2‖^2),Fintype.sum_prod_type]
  simp only [directionLengthSq]
  exact Finset.sum_comm

private theorem measurable_schurFlagColumnIntegral_family (j : Fin k) :
    Measurable (fun p : F × P ↦ schurFlagColumnIntegral (schurFlagFrameOfCoords p.1) j (p.2 j)) := by
  let g (p : F × P) := p.2 j
  let v (p : F × P) := g p (Fin.last j.val)
  have hg : Continuous g := (continuous_apply j).comp continuous_snd
  have hv : Continuous v := (continuous_apply _).comp hg
  have hM : Continuous (fun p : F × P ↦ (schurFlagFrameOfCoords p.1).submatrix id (flagPrefixIndex j)) :=
    (continuous_schurFlagFrameOfCoords.comp continuous_fst).matrix_submatrix _ _
  have hE : Continuous (fun p : F × P ↦ directionLengthSq
      (((schurFlagFrameOfCoords p.1).submatrix id (flagPrefixIndex j)) *ᵥ g p)) :=
    continuous_directionLengthSq.comp (hM.matrix_mulVec hg)
  exact (ENNReal.measurable_ofReal.comp (((hv.norm.pow 2).pow _).measurable)).mul
    (ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp hE.neg).measurable))

private theorem measurable_schurFlagColumnProduct :
    Measurable (fun p : F × P ↦ ∏ j : Fin k, schurFlagColumnIntegral
      (schurFlagFrameOfCoords p.1) j (p.2 j)) :=
  Finset.measurable_fun_prod _ (fun j _ ↦ measurable_schurFlagColumnIntegral_family j)

theorem measurable_schurFlagHaarChartDensity : Measurable (schurFlagHaarChartDensity (k := k) (m := m)) :=
  measurable_schurFlagColumnProduct.lintegral_prod_right'.const_mul _

private theorem ae_schurFlagGaussianFrameDomain_volume :
    ∀ᵐ x ∂(volume : Measure E), x ∈ schurFlagGaussianFrameDomain k m := by
  let e := schurFlagFrameColumnSplit k m
  have h : ∀ᵐ p : F × P ∂volume, (schurFlagPrefixUpper (k := k) p.2).det ≠ 0 := by
    change ∀ᵐ p : F × P ∂(volume : Measure F).prod volume, (schurFlagPrefixUpper p.2).det ≠ 0
    rw [ae_prod_iff_ae_ae]
    · exact Filter.Eventually.of_forall (fun _ ↦ ae_schurFlagPrefixUpper_det_ne_zero)
    · have hu : Continuous (schurFlagPrefixUpper (k := k)) := by
        apply continuous_matrix
        intro i j
        by_cases hij : i ≤ j
        · simp only [schurFlagPrefixUpper,Matrix.of_apply,dite_eq_left hij]
          exact (continuous_apply _).comp (continuous_apply j)
        · simp only [schurFlagPrefixUpper,Matrix.of_apply,dite_eq_right hij]
          exact continuous_const
      exact (measurableSet_eq_fun ((hu.matrix_det.measurable).comp measurable_snd) measurable_const).compl
  have h₀ := (volume_preserving_schurFlagFrameColumnSplit (k := k) (m := m)).quasiMeasurePreserving.ae h
  filter_upwards [h₀] with x hx
  change (schurFlagUpperDirection k m x).det ≠ 0
  rw [schurFlagUpperDirection_split]
  exact hx

private theorem volume_schurFlagGaussianFrame_reweighted
    (f : F → ℝ≥0∞) (hf : Measurable f) :
    let C := schurFlagChartReadout k m
    let S := C '' schurFlagGaussianFrameRange k m
    (∫⁻ y in S, ENNReal.ofReal (Real.exp (-directionLengthSq y)) * f (schurFlagHaarReadout (C.symm y))) =
      ∫⁻ u, (∫⁻ t : P, ∏ j : Fin k, schurFlagColumnIntegral (schurFlagFrameOfCoords u) j (t j)) * f u := by
  intro C S
  let G (y : E) := ENNReal.ofReal (Real.exp (-directionLengthSq y)) * f (schurFlagHaarReadout (C.symm y))
  have h := setLIntegral_schurFlagGaussianFrameChart (k := k) (m := m) G
  change ∫⁻ y in S, G y = _ at h
  rw [h,Measure.restrict_eq_self_of_ae_mem ae_schurFlagGaussianFrameDomain_volume]
  let e := schurFlagFrameColumnSplit k m
  let L (p : F × P) := (∏ j : Fin k, schurFlagColumnIntegral (schurFlagFrameOfCoords p.1) j (p.2 j)) * f p.1
  have hL : Measurable L := measurable_schurFlagColumnProduct.mul (hf.comp measurable_fst)
  have hEq : ∀ᵐ x ∂(volume : Measure E),
      ENNReal.ofReal ((∏ p : FlagLowerEntry k, ‖schurFlagUpperDirection k m x p.1 p.1‖ ^ 2) *
        ∏ j : Fin k, ‖schurFlagUpperDirection k m x j j‖ ^ (2*m)) * G (C (schurFlagGaussianFrame x)) =
        L (e x) := by
    filter_upwards [ae_schurFlagGaussianFrameDomain_volume] with x hx
    let V := schurFlagLocalFrame x
    let t := (e x).2
    have hV : V = schurFlagFrameOfCoords (e x).1 := schurFlagLocalFrame_eq_ofCoords x
    have hT := schurFlagUpperDirection_split x
    have hFrame : schurFlagGaussianFrame x = V * schurFlagPrefixUpper t := congrArg (V * ·) hT
    have hEnergy : directionLengthSq (C (schurFlagGaussianFrame x)) =
        ∑ j : Fin k, directionLengthSq ((V.submatrix id (flagPrefixIndex j)) *ᵥ t j) := by
      rw [hFrame,directionLengthSq_schurFlagChartReadout]
      exact Finset.sum_congr rfl (fun j _ ↦ congrArg directionLengthSq (schurFlagPrefixUpper_mul_col V t j))
    have hJac := (abs_det_fderiv_schurFlagGaussianFrame_coordinates x).symm.trans
      (abs_det_fderiv_schurFlagGaussianFrame_prefix x t hT)
    change ENNReal.ofReal _ * (ENNReal.ofReal (Real.exp (-directionLengthSq (C (schurFlagGaussianFrame x)))) *
      f (schurFlagHaarReadout (C.symm (C (schurFlagGaussianFrame x))))) = L (e x)
    rw [C.symm_apply_apply,schurFlagHaarReadout_gaussianFrame x hx,hJac,hEnergy,
      ← Finset.sum_neg_distrib,Real.exp_sum]
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity),ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity),
      ← mul_assoc,← Finset.prod_mul_distrib]
    unfold L schurFlagColumnIntegral
    rw [← hV]
    rfl
  rw [lintegral_congr_ae hEq]
  calc
    _ = ∫⁻ p : F × P, L p :=
      volume_preserving_schurFlagFrameColumnSplit.lintegral_comp hL
    _ = _ := by
      change (∫⁻ p : F × P, L p ∂(volume : Measure F).prod volume) = _
      rw [lintegral_prod _ hL.aemeasurable]
      apply lintegral_congr
      intro u
      exact lintegral_mul_const (f u) (measurable_schurFlagColumnProduct.comp ((measurable_const (a := u)).prodMk measurable_id))

theorem schurFlagHaarChartLaw_eq_withDensity :
    schurFlagHaarChartLaw k m = volume.withDensity schurFlagHaarChartDensity := by
  let C := schurFlagChartReadout k m
  let R₀ := schurFlagGaussianFrameRange k m
  let S := C '' R₀
  let γ := circularGaussian (1/2)
  let μ := Measure.pi (fun _ : SchurFlagChartIndex k m ↦ γ)
  let ν := circularGaussianRowArrayLaw R (Fin k) (1/2)
  have hC : MeasurePreserving C ν μ :=
    measurePreserving_schurFlagPivotCoordinates γ
  have hS : MeasurableSet S := by
    have he : S = C.symm ⁻¹' R₀ := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        change C.symm (C z) ∈ R₀
        rwa [C.symm_apply_apply]
      · intro hy
        exact ⟨C.symm y,hy,C.apply_symm_apply y⟩
    rw [he]
    exact measurableSet_schurFlagGaussianFrameRange.preimage C.symm.toLinearMap.toContinuousLinearMap.continuous.measurable
  have hAE : ∀ᵐ y ∂μ, y ∈ S := by
    rw [← hC.map_eq]
    apply (ae_map_iff hC.measurable.aemeasurable (p := fun y ↦ y ∈ S) hS).mpr
    filter_upwards [ae_gaussianColumns_mem_schurFlagGaussianFrameRange (k := k) (m := m)
      (by norm_num : (1/2 : ℝ≥0) ≠ 0)] with x hx
    exact ⟨x,hx,rfl⟩
  rw [← map_gaussianColumns_schurFlagHaarReadout (by norm_num : (1/2 : ℝ≥0) ≠ 0)]
  apply Measure.ext_of_lintegral
  intro f hf
  let H (y : E) := f (schurFlagHaarReadout (C.symm y))
  have hH : Measurable H := hf.comp (measurable_schurFlagHaarReadout.comp
    C.symm.toLinearMap.toContinuousLinearMap.continuous.measurable)
  have hInd : (∫⁻ y, H y ∂μ) = ∫⁻ y, S.indicator H y ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hAE] with y hy
    exact (indicator_of_mem hy _).symm
  have hD := lintegral_gaussianPi_eq_energy (σ := 1/2) (by norm_num) (hH.indicator hS)
  have hnorm : 2 * ((1/2 : ℝ≥0) : ℝ) = 1 := by norm_num
  have hπ : 2 * Real.pi * ((1/2 : ℝ≥0) : ℝ) = Real.pi := by
    calc _ = Real.pi * (2 * ((1/2 : ℝ≥0) : ℝ)) := by ring
         _ = _ := by rw [hnorm,mul_one]
  rw [hπ,hnorm] at hD
  simp only [div_one] at hD
  have hMul : (fun x : E ↦ ENNReal.ofReal (Real.exp (-directionLengthSq x)) * S.indicator H x) =
      S.indicator (fun x ↦ ENNReal.ofReal (Real.exp (-directionLengthSq x)) * H x) := by
    funext x
    by_cases hx : x ∈ S <;> simp [hx]
  change (∫⁻ y, S.indicator H y ∂μ) = _ at hD
  rw [hMul] at hD
  conv_rhs at hD => rw [lintegral_indicator hS]
  have hR := volume_schurFlagGaussianFrame_reweighted f hf
  change (∫⁻ y in S, ENNReal.ofReal (Real.exp (-directionLengthSq y)) * H y) = _ at hR
  rw [hR] at hD
  rw [lintegral_map hf measurable_schurFlagHaarReadout]
  have he : (fun x : Matrix R (Fin k) ℂ ↦ f (schurFlagHaarReadout x)) = H ∘ C := by
    funext x
    change _ = f (schurFlagHaarReadout (C.symm (C x)))
    rw [C.symm_apply_apply]
  rw [he]
  calc
    _ = ∫⁻ y, H y ∂μ := hC.lintegral_comp hH
    _ = _ := by
      rw [hInd,hD,lintegral_withDensity_eq_lintegral_mul _ measurable_schurFlagHaarChartDensity hf,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro u
      change _ = (ENNReal.ofReal (Real.pi⁻¹ ^ Fintype.card (SchurFlagChartIndex k m)) *
        ∫⁻ t : P, ∏ j, schurFlagColumnIntegral (schurFlagFrameOfCoords u) j (t j)) * f u
      exact (mul_assoc _ _ _).symm

end NHBandPoisson
