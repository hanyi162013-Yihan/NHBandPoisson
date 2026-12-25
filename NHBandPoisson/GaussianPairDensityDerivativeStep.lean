module

public import NHBandPoisson.RealDensityDerivativeChain
public import NHBandPoisson.GaussianPairWeightedDensityShift
public import NHBandPoisson.GaussianPairDensityTranslationBounds

/-! A two-mode density increases the available derivative order by
one. Higher derivatives use the same weighted convolution operator. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Interval ENNReal NNReal

namespace NHBandPoisson.RealDensityDerivativeChain

set_option maxHeartbeats 3250000 in
def add_gaussianPair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hInd : IndepFun X Y μ)
    {v w : ℝ≥0} (hv : v ≠ 0) (hw : w ≠ 0)
    (hMap : μ.map X = volume.withDensity (fun t ↦ ENNReal.ofReal (gaussianPairSquaredNormDensity v w t)))
    {B : ℝ} (hB : 0 ≤ B)
    (hConc : ∀ s e : ℝ, 0 ≤ e → μ.map Y (Ioc s (s+e)) ≤ ENNReal.ofReal (B*e))
    {m : ℕ} (D : RealDensityDerivativeChain (μ.map Y) m) :
    RealDensityDerivativeChain (μ.map (fun p ↦ X p+Y p)) (m+1) := by
  let g := gaussianPairSquaredNormDensityPower v w
  let C := gaussianPairSquaredNormDensityBound v w
  let Q := gaussianPairRadialRateBound v w
  let U (j : ℕ) := C*Q^j
  let J (j : ℕ) (t : ℝ) := ∫ p, g j (t-Y p) ∂μ
  let r := gaussianPairRadialDensityPower v w 0 0
  let ρ := volume.withDensity (fun t ↦ ENNReal.ofReal (g 1 t))
  let F (j : ℕ) (t : ℝ) := ∫ y, D.value j (t-y) ∂ρ
  let V : ℕ → ℝ → ℝ
    | 0 => J 0
    | j+1 => fun t ↦ r*D.value j t-F j t
  let M (j : ℕ) : ℝ :=
    match j with
    | 0 => U 0+(U 1+U 0*B)+2*U 0
    | j+1 => |r| *D.bound j+D.bound j*ρ.real univ
  have hU (j : ℕ) : 0 ≤ U j := by
    unfold U C Q gaussianPairSquaredNormDensityBound gaussianPairRadialRateBound gaussianRealDensityUpperBound
    positivity
  have hgM (j : ℕ) : Measurable (g j) := measurable_gaussianPairSquaredNormDensityPower _ _ _
  have hg (j : ℕ) (t : ℝ) : g j t ∈ Icc 0 (U j) := gaussianPairSquaredNormDensityPower_mem_Icc _ _ _ _
  have hT (j : ℕ) : IntegrableTranslationBound (g j) (2*U j) :=
    integrableTranslationBound_gaussianPairSquaredNormDensityPower hv hw j
  haveI : IsFiniteMeasure ρ := isFiniteMeasure_withDensity_ofReal (hT 1).integrable.hasFiniteIntegral
  have hD₀ := D.bounds 0 (Nat.zero_le m)
  have hJ := gaussianPairWeightedDensityShift_properties hY hD₀.continuous D.tailIntegral hB hConc v w 0
  have hJ₀ : ∀ t, J 0 t ∈ Icc 0 (U 0) := hJ.2.1
  have hJL (s t : ℝ) : |J 0 s-J 0 t| ≤ (U 1+U 0*B)*|s-t| := hJ.2.2.1 s t
  have hJD (t : ℝ) : HasDerivAt (J 0) (r*D.value 0 t-J 1 t) t := hJ.2.2.2 t
  have hJTr : IntegrableTranslationBound (J 0) (2*U 0) := (hT 0).integral_shift μ hY
  have hM₀ : U 0 ≤ M 0 ∧ U 1+U 0*B ≤ M 0 ∧ 2*U 0 ≤ M 0 := by
    have hP : 0 ≤ U 0*B := mul_nonneg (hU 0) hB
    change U 0 ≤ U 0+(U 1+U 0*B)+2*U 0 ∧
      U 1+U 0*B ≤ U 0+(U 1+U 0*B)+2*U 0 ∧ 2*U 0 ≤ U 0+(U 1+U 0*B)+2*U 0
    refine ⟨?_,?_,?_⟩ <;> linarith [hU 0,hU 1]
  refine ⟨V,M,?_,fun t ↦ (hJ₀ t).1,?_,?_⟩
  · intro j hj
    cases j with
    | zero =>
      refine ⟨(hU 0).trans hM₀.1,fun t ↦ ?_,fun s t ↦ ?_,hJTr.mono hM₀.2.2⟩
      · rw [show V 0 t = J 0 t from rfl,abs_of_nonneg (hJ₀ t).1]
        exact (hJ₀ t).2.trans hM₀.1
      · exact (hJL s t).trans (mul_le_mul_of_nonneg_right hM₀.2.1 (abs_nonneg _))
    | succ j =>
      have hBnd := D.bounds j (by omega)
      exact (hBnd.const_mul r).sub (hBnd.integral_shift ρ measurable_id)
  · intro j hj t
    cases j with
    | zero =>
      have hComm : J 1 t = F 0 t :=
        integral_shift_of_map_eq_withDensity_comm hY hD₀.translation.measurable (hgM 1) D.nonneg
          (fun y ↦ (hg 1 y).1) D.measure_eq_withDensity t
      change HasDerivAt (J 0) (r*D.value 0 t-F 0 t) t
      rw [← hComm]
      exact hJD t
    | succ j =>
      have hj' : j < m := by omega
      have hD' := D.hasDeriv j hj'
      have hF := (D.bounds j hj'.le).hasDerivAt_integral_shift ρ measurable_id
        (D.bounds (j+1) (by omega)) hD' t
      exact ((hD' t).const_mul r).sub hF
  · have hEq : μ.map X = volume.withDensity (fun t ↦ ENNReal.ofReal (g 0 t)) := by
      simpa only [g,gaussianPairSquaredNormDensityPower_zero] using hMap
    exact measureReal_map_add_Ioi_sub_Ioi_eq_intervalIntegral_of_indepFun hX hY hInd
      (hgM 0) (fun t ↦ (hg 0 t).1) (fun t ↦ (hg 0 t).2)
      (measureReal_Ioi_sub_Ioi_eq_intervalIntegral_of_withDensity hEq (hgM 0)
        (fun t ↦ (hg 0 t).1) (fun t ↦ (hg 0 t).2))

end NHBandPoisson.RealDensityDerivativeChain
