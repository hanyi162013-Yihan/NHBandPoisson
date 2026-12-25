module

public import NHBandPoisson.GinibreHaarSmallBall
public import NHBandPoisson.GinibreCyclicAngularPenalty
public import NHBandPoisson.SchurFlagDeterminantBounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Haar small-ball bounds imply the dimension-sharp Gaussian step integral. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators ENNReal ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

private theorem lintegral_exp_neg_mul_eq_cdf {I : Type*} [MeasurableSpace I]
    (μ : Measure I) [IsFiniteMeasure μ] (u : I → ℝ) (hu : Measurable u) (hu₀ : ∀ x, 0 ≤ u x)
    {t : ℝ} (ht : 0 < t) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-t*u x)) ∂μ) =
      ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (t*Real.exp (-t*y))*μ {x | u x<y} := by
  let b (y : ℝ) := ENNReal.ofReal (t*Real.exp (-t*y))
  let S : Set (I × ℝ) := {p | u p.1<p.2}
  let B := S.indicator (fun p : I × ℝ ↦ b p.2)
  have hS : MeasurableSet S := measurableSet_lt (hu.comp measurable_fst) measurable_snd
  have hb : Measurable b := ENNReal.measurable_ofReal.comp
    ((Real.continuous_exp.measurable.comp (measurable_id.const_mul (-t))).const_mul t)
  have hB : Measurable B := (hb.comp measurable_snd).indicator hS
  have hRow (x : I) : (∫⁻ y, B (x,y)) = ENNReal.ofReal (Real.exp (-t*u x)) := by
    have he : (fun y ↦ B (x,y)) = (Ioi (u x)).indicator b := rfl
    rw [he,lintegral_indicator measurableSet_Ioi]
    have hI : IntegrableOn (fun y : ℝ ↦ t*Real.exp (-t*y)) (Ioi (u x)) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) _).const_mul _
    rw [show b = fun y ↦ ENNReal.ofReal (t*Real.exp (-t*y)) from rfl,
      ← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ by positivity),
      integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr ht)]
    congr 1
    field_simp
  have hCol (y : ℝ) : (∫⁻ x, B (x,y) ∂μ) = b y*μ {x | u x<y} := by
    have he : (fun x ↦ B (x,y)) = {x | u x<y}.indicator (fun _ ↦ b y) := rfl
    rw [he,lintegral_indicator (measurableSet_lt hu measurable_const),setLIntegral_const]
  calc
    _ = ∫⁻ x : I, (∫⁻ y : ℝ, B (x,y)) ∂μ := lintegral_congr (fun x ↦ (hRow x).symm)
    _ = ∫⁻ p, B p ∂μ.prod volume := (lintegral_prod B hB.aemeasurable).symm
    _ = ∫⁻ y : ℝ, ∫⁻ x, B (x,y) ∂μ := lintegral_prod_symm B hB.aemeasurable
    _ = _ := by
      simp_rw [hCol]
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro y
      by_cases hy : 0 < y
      · rw [indicator_of_mem (show y ∈ Ioi (0:ℝ) from hy)]
      · have he : {x | u x<y} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hy ((hu₀ x).trans_lt hx)
        simp [indicator_of_notMem (show y ∉ Ioi (0:ℝ) from hy),he]

private theorem lintegral_cdf_power_exp (C p t : ℝ) (hC : 0 ≤ C) (hp : 0 ≤ p) (ht : 0 < t) :
    (∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (C*y^p*(t*Real.exp (-t*y)))) =
      ENNReal.ofReal (C*Real.Gamma (p+1)*t^(-p)) := by
  have hI : IntegrableOn (fun y : ℝ ↦ y^p*Real.exp (-t*y)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := p) (b := t)
      (by linarith) zero_lt_one ht
    simpa only [Real.rpow_one,neg_mul] using h
  have hI' : IntegrableOn (fun y : ℝ ↦ C*y^p*(t*Real.exp (-t*y))) (Ioi 0) := by
    have hEq (y : ℝ) : C*y^p*(t*Real.exp (-t*y)) = (C*t)*(y^p*Real.exp (-t*y)) := by ring
    simp_rw [hEq]
    exact hI.const_mul _
  have hnn : ∀ᵐ y ∂(volume : Measure ℝ).restrict (Ioi 0), 0 ≤ C*y^p*(t*Real.exp (-t*y)) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with y hy
    exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (le_of_lt hy) _)) (by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hI' hnn]
  congr 1
  have hEq (y : ℝ) : C*y^p*(t*Real.exp (-t*y)) = (C*t)*(y^p*Real.exp (-(t*y))) := by ring_nf
  simp_rw [hEq]
  rw [integral_const_mul]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=p+1) (by linarith) ht
  rw [add_sub_cancel_right] at h
  rw [h,one_div,Real.inv_rpow ht.le,Real.rpow_add ht,Real.rpow_one,mul_inv,
    Real.rpow_neg ht.le]
  field_simp

variable {k l : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F

theorem measurable_ginibreAngularStepEnergy :
    Measurable (ginibreAngularStepEnergy (k:=k)) := by
  have h : Continuous (fun V : U ↦ V.val-(1:M)) := continuous_subtype_val.sub continuous_const
  exact (Complex.continuous_re.comp (h.matrix_conjTranspose.matrix_mul h).matrix_trace).measurable

private theorem ginibreAngularStepEnergy_cdf_le (hk : 0 < k) {y : ℝ} (hy : 0 < y) :
    (complexUnitaryHaar F) {V : U | ginibreAngularStepEnergy V<y} ≤
      ENNReal.ofReal ((20*(k:ℝ)^3)^(k*k)*y^(((k*k:ℕ):ℝ)/2)) := by
  have hSub : {V : U | ginibreAngularStepEnergy V<y} ⊆ ginibreUnitaryEntryBall (Real.sqrt y) := by
    intro V hV
    let A : M := V.val-1
    have hV' : (Aᴴ*A).trace.re<y := hV
    change ‖A‖ ≤ Real.sqrt y
    apply (Matrix.norm_le_iff (Real.sqrt_nonneg _)).mpr
    intro i j
    have hEntry : ‖A i j‖^2 ≤ (Aᴴ*A).trace.re := by
      rw [trace_re_conjTranspose_mul_eq_sum_directionLengthSq]
      exact (Finset.single_le_sum (f:=fun a : F ↦ ‖A i a‖^2)
        (fun a _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f:=fun a : F ↦ directionLengthSq (A a))
          (fun a _ ↦ directionLengthSq_nonneg _) (Finset.mem_univ i))
    exact (Real.le_sqrt (norm_nonneg _) hy.le).mpr (hEntry.trans hV'.le)
  refine (measure_mono hSub).trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top (complexUnitaryHaar F) _)]
  apply ENNReal.ofReal_le_ofReal
  refine (measureReal_ginibreUnitaryEntryBall_le hk (Real.sqrt_pos.mpr hy)).trans_eq ?_
  rw [mul_pow,Real.sqrt_eq_rpow]
  congr 1
  rw [show (y^(1/2:ℝ))^(k*k) = (y^(1/2:ℝ))^((k*k:ℕ):ℝ) from
    (Real.rpow_natCast _ _).symm,← Real.rpow_mul hy.le]
  congr 1
  ring

/-- One Haar Gaussian step has order (t^{-k^2/2}), with an explicit dimension-dependent constant. -/
theorem lintegral_ginibreHaarAngularStep_le (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    (∫⁻ V : U, ginibreHaarAngularStep t V ∂complexUnitaryHaar F) ≤
      ENNReal.ofReal ((20*(k:ℝ)^3)^(k*k) * Real.Gamma (((k*k:ℕ):ℝ)/2+1) *
        t^(-(((k*k:ℕ):ℝ)/2))) := by
  let C := (20*(k:ℝ)^3)^(k*k)
  let p := ((k*k:ℕ):ℝ)/2
  unfold ginibreHaarAngularStep
  rw [lintegral_exp_neg_mul_eq_cdf _ ginibreAngularStepEnergy measurable_ginibreAngularStepEnergy
    ginibreAngularStepEnergy_nonneg ht]
  calc
    _ ≤ ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (C*y^p*(t*Real.exp (-t*y))) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with y hy
      have hy' : 0 < y := hy
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C*y^p),mul_comm]
      gcongr
      exact ginibreAngularStepEnergy_cdf_le hk hy'
    _ = _ := lintegral_cdf_power_exp C p t (by positivity) (by positivity) ht

/-- The bound on a closed ring integrates (l=L-1) independent Gaussian steps. -/
theorem lintegral_ginibreRingAngularPenalty_gaussian_le (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    (∫⁻ Y : Fin (l+1) → U, ENNReal.ofReal (Real.exp (-t*(∑ i, ginibreRingAngularGap Y i)))
      ∂Measure.pi (fun _ : Fin (l+1) ↦ complexUnitaryHaar F)) ≤
      (ENNReal.ofReal ((20*(k:ℝ)^3)^(k*k)*Real.Gamma (((k*k:ℕ):ℝ)/2+1) *
        (2*t)^(-(((k*k:ℕ):ℝ)/2))))^l :=
  (lintegral_ginibreRingAngularPenalty_le t ht.le).trans
    (pow_le_pow_left' (lintegral_ginibreHaarAngularStep_le hk (by positivity)) _)

/-- A fixed departure from the angular chart retains the Gaussian normalization and gains an exponential. -/
theorem lintegral_ginibreRingAngularPenalty_outside_le (hk : 0 < k) {t δ : ℝ}
    (ht : 0 < t) :
    (∫⁻ Y : Fin (l+1) → U,
      {Y : Fin (l+1) → U | ∃ i, δ ≤ ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i)}.indicator
        (fun Y ↦ ENNReal.ofReal (Real.exp (-t*(∑ i, ginibreRingAngularGap Y i)))) Y
      ∂Measure.pi (fun _ : Fin (l+1) ↦ complexUnitaryHaar F)) ≤
      ENNReal.ofReal (Real.exp (-t*δ)) *
        (ENNReal.ofReal ((20*(k:ℝ)^3)^(k*k)*Real.Gamma (((k*k:ℕ):ℝ)/2+1) *
          t^(-(((k*k:ℕ):ℝ)/2))))^l := by
  let μ := Measure.pi (fun _ : Fin (l+1) ↦ complexUnitaryHaar F)
  let B := {Y : Fin (l+1) → U | ∃ i, δ ≤ ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i)}
  let g (Y : Fin (l+1) → U) := ENNReal.ofReal (Real.exp (-(t/2)*(∑ i, ginibreRingAngularGap Y i)))
  let c := ENNReal.ofReal (Real.exp (-t*δ))
  have hP (Y : Fin (l+1) → U) :
      B.indicator (fun Y ↦ ENNReal.ofReal (Real.exp (-t*(∑ i, ginibreRingAngularGap Y i)))) Y ≤ c*g Y := by
    by_cases hY : Y∈B
    · rw [indicator_of_mem hY]
      obtain ⟨i,hi⟩ := hY
      have hSum : δ ≤ ∑ j, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y j) :=
        hi.trans (Finset.single_le_sum (fun j _ ↦ ginibreAngularStepEnergy_nonneg _) (Finset.mem_univ i))
      unfold c g
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,sum_ginibreRingAngularGap]
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have h := mul_le_mul_of_nonneg_left hSum ht.le
      linarith only [h]
    · rw [indicator_of_notMem hY]
      exact bot_le
  calc
    _ ≤ ∫⁻ Y, c*g Y ∂μ := lintegral_mono hP
    _ = c*(∫⁻ Y, g Y ∂μ) := lintegral_const_mul' c g ENNReal.ofReal_ne_top
    _ ≤ _ := by
      have h := lintegral_ginibreRingAngularPenalty_gaussian_le (l:=l) hk
        (show 0 < t/2 by positivity)
      have he : 2*(t/2)=t := by ring
      rw [he] at h
      gcongr

end NHBandPoisson
