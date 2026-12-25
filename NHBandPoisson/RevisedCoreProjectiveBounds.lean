module

public import NHBandPoisson.RevisedCoreMatrixSmallBall

/-! Lower and upper tails for a fixed linear image of a projective null
line. The lower tail requires no energy clipping. -/

@[expose] public noncomputable section

open MeasureTheory Set Matrix
open scoped ENNReal

namespace NHBandPoisson

variable {m W N : ℕ} {I : Type*} [Fintype I] {p : Fin m}
local notation "V" => (Fin m → ℂ)

theorem revisedCore_total_complex {J : Type*} [Fintype J] (z : ℂ) (v : J → ℂ) :
    directionTotal (z • v) = ‖z‖^2 * directionTotal v := by
  simp only [directionTotal,Pi.smul_apply,norm_smul,mul_pow,Finset.mul_sum]

theorem revisedCore_average_complex (b : Fin m → ℝ) (z : ℂ) (hz : z ≠ 0) (v : V) :
    directionAverage b (z • v) = directionAverage b v := by
  have h : (∑ i, b i * ‖(z • v) i‖^2) = ‖z‖^2 * ∑ i, b i * ‖v i‖^2 := by
    simp only [Pi.smul_apply,norm_smul,mul_pow,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
  rw [directionAverage,h,revisedCore_total_complex,
    mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))]
  rfl

theorem revisedCore_smallimage_smul (N : ℕ) (A : Matrix I (Fin m) ℂ)
    (z : ℂ) (hz : z ≠ 0) (v : V) :
    z • v ∈ revisedCoreSmallImage N A ↔ v ∈ revisedCoreSmallImage N A := by
  simp only [revisedCoreSmallImage,mem_ofPred_eq,Matrix.mulVec_smul,revisedCore_total_complex]
  rw [mul_left_comm _ (‖z‖^2),mul_left_comm (revisedCoreLevelSize N^2*_) (‖z‖^2),
    mul_lt_mul_iff_right₀ (sq_pos_of_pos (norm_pos_iff.mpr hz))]

def revisedCoreLargeImage (W : ℕ) (c H : ℝ) (b : Fin m → ℝ) (A : Matrix I (Fin m) ℂ) :=
  {v : V | directionAverage b v ≤ 1-c ∧
    H * matrixSquareMass A * directionTotal v < (W:ℝ) * directionTotal (A *ᵥ v)}

theorem measurable_revisedCoreLargeImage (W : ℕ) (c H : ℝ) (b : Fin m → ℝ)
    (A : Matrix I (Fin m) ℂ) : MeasurableSet (revisedCoreLargeImage W c H b A) := by
  refine (measurableSet_le (measurable_directionAverage b) measurable_const).inter ?_
  change MeasurableSet {v : V | H * matrixSquareMass A * directionTotal v <
    (W:ℝ) * directionTotal (A *ᵥ v)}
  apply measurableSet_lt <;> unfold directionTotal <;> fun_prop

theorem revisedCore_largeimage_smul (W : ℕ) (c H : ℝ) (b : Fin m → ℝ) (A : Matrix I (Fin m) ℂ)
    (z : ℂ) (hz : z ≠ 0) (v : V) :
    z • v ∈ revisedCoreLargeImage W c H b A ↔ v ∈ revisedCoreLargeImage W c H b A := by
  simp only [revisedCoreLargeImage,mem_ofPred_eq,Matrix.mulVec_smul,revisedCore_total_complex,
    revisedCore_average_complex b z hz]
  rw [mul_left_comm _ (‖z‖^2),mul_left_comm (W:ℝ) (‖z‖^2),
    mul_lt_mul_iff_right₀ (sq_pos_of_pos (norm_pos_iff.mpr hz))]

theorem DirectionSpectrum.revisedCore_event {M : DirectionArray p} {b : Fin m → ℝ}
    (h : DirectionSpectrum W M b) (S : Set V) (hS : MeasurableSet S)
    (hd : ∀ z : ℂ, z ≠ 0 → ∀ v, z • v ∈ S ↔ v ∈ S) {C D : ℝ≥0∞}
    (hc : C ≠ ∞) (hd' : D ≠ ∞)
    (ht : ∀ d, C * (∫⁻ v in S, directionDensity W b d v ∂directionGaussian (Fin m)) ≤
      D * ∫⁻ v, directionDensity W b d v ∂directionGaussian (Fin m)) :
    C * directionArrayLaw p {Z | directionNull (Z+M) ∈ S} ≤ D := by
  let f := S.indicator (fun _ ↦ (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hS
  have hi (z : ℂ) (hz : z ≠ 0) (v : V) : f (z • v) = f v := by
    by_cases hv : v ∈ S
    · exact (indicator_of_mem ((hd z hz v).mpr hv) _).trans (indicator_of_mem hv (fun _ ↦ (1:ℝ≥0∞))).symm
    · exact (indicator_of_notMem (mt (hd z hz v).mp hv) _).trans (indicator_of_notMem hv _).symm
  have hn := h.integral (f:=fun _ ↦ 1) measurable_const (fun _ _ _ ↦ rfl)
  simp only [lintegral_const,measure_univ,mul_one] at hn
  have hm : Measurable (fun Z ↦ directionNull (Z+M)) :=
    (measurable_directionNull _).comp (continuous_id.add continuous_const).measurable
  have he : directionArrayLaw p {Z | directionNull (Z+M) ∈ S} =
      ∫⁻ Z, f (directionNull (Z+M)) ∂directionArrayLaw p := by
    rw [← lintegral_map hf hm]
    unfold f
    rw [lintegral_indicator hS,setLIntegral_one,Measure.map_apply hm hS]
    rfl
  rw [he,h.integral hf hi]
  calc
    _ ≤ D * ∫⁻ d, ∫⁻ v, directionDensity W b d v ∂directionGaussian (Fin m)
        ∂directionCofactorLaw M := by
      rw [← lintegral_const_mul' _ _ hc,← lintegral_const_mul' _ _ hd']
      apply lintegral_mono
      intro d
      have he' (v : V) : directionDensity W b d v * f v = S.indicator (directionDensity W b d) v := by
        by_cases hv : v ∈ S <;> simp [f,hv]
      simp_rw [he']
      rw [lintegral_indicator hS]
      exact ht d
    _ = D := by rw [← hn,mul_one]

theorem DirectionSpectrum.revisedCore_small {M : DirectionArray p} {b : Fin m → ℝ}
    (h : DirectionSpectrum W M b) (hm : 4 ≤ m) (hW : W ≤ 2*m) (hN : 0 < N)
    (hb : ∀ i, b i ∈ Icc (0:ℝ) 3) (A : Matrix I (Fin m) ℂ) :
    (N:ℝ≥0∞) * directionArrayLaw p {Z | directionNull (Z+M) ∈ revisedCoreSmallImage N A} ≤
      ENNReal.ofReal (16*revisedCoreMoveCost) := by
  apply h.revisedCore_event _ (measurable_revisedCoreSmallImage _ _)
    (revisedCore_smallimage_smul _ _) (by simp) ENNReal.ofReal_ne_top
  intro d
  have hd := (measurable_directionDensity (W:=W) b).comp
    (show Measurable (fun x : V ↦ (d,x)) from measurable_const.prodMk measurable_id)
  simp only [Function.comp_def] at hd
  let S := revisedCoreSmallImage N A
  have hS : MeasurableSet S := measurable_revisedCoreSmallImage _ _
  rw [directionGaussian_density,← lintegral_indicator hS,
    lintegral_withDensity_eq_lintegral_mul _ measurable_directionPinDensity (hd.indicator hS),
    lintegral_withDensity_eq_lintegral_mul _ measurable_directionPinDensity hd]
  have he (v : V) : directionPinDensity v * S.indicator (directionDensity W b d) v =
      S.indicator (revisedCoreWeight W b d) v := by
    by_cases hv : v ∈ S <;> simp [hv,revisedCoreWeight]
  simp only [Pi.mul_apply,he]
  rw [lintegral_indicator hS]
  exact revisedCore_matrix_smallball hm hW hN b hb d A

theorem revisedCore_zero_mass {A : Matrix I (Fin m) ℂ} (ha : matrixSquareMass A = 0) :
    A = 0 := by
  ext i j
  rw [revisedCore_mass_rows] at ha
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ show 0 ≤ directionTotal (A i) from Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp
    ha i (Finset.mem_univ _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg ‖A i j‖)).mp h j (Finset.mem_univ _)))

theorem DirectionSpectrum.revisedCore_large {M : DirectionArray p} {b : Fin m → ℝ}
    (h : DirectionSpectrum W M b) (hw : W ≤ m+1) (hb : ∀ i, 0 ≤ b i)
    (A : Matrix I (Fin m) ℂ) {c H : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (hH : 0 < H) :
    ENNReal.ofReal H * directionArrayLaw p
      {Z | directionNull (Z+M) ∈ revisedCoreLargeImage W c H b A} ≤
      ENNReal.ofReal (3*directionBound c) := by
  apply h.revisedCore_event _ (measurable_revisedCoreLargeImage _ _ _ _ _)
    (revisedCore_largeimage_smul _ _ _ _ _) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  intro d
  let S := revisedCoreLargeImage W c H b A
  have hS : MeasurableSet S := measurable_revisedCoreLargeImage _ _ _ _ _
  by_cases ha : 0 < matrixSquareMass A
  swap
  · have he : S = ∅ := by
      have hz := (matrixSquareMass_nonneg A).antisymm (le_of_not_gt ha)
      have ha' := revisedCore_zero_mass hz.symm
      apply Set.eq_empty_of_forall_notMem
      intro v hv
      have h' := hv.2
      rw [ha'] at h'
      simp [matrixSquareMass,directionTotal] at h'
    rw [show revisedCoreLargeImage W c H b A = ∅ from he]
    simp
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top).mp
  refine le_trans ?_ (direction_matrix_moment hc hc' b hb A d (by simpa using hw))
  rw [← lintegral_indicator hS,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro v
  dsimp only
  by_cases hv : v ∈ S
  · rw [indicator_of_mem hv,directionClip,ite_eq_left hv.1,directionDensity,
      ← ENNReal.ofReal_mul hH.le,← ENNReal.ofReal_mul ha.le]
    apply ENNReal.ofReal_le_ofReal
    have ht : 0 < directionTotal v := by
      by_contra! hn
      have h0 := (show 0 ≤ directionTotal v from Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).antisymm hn
      have he : v = 0 := funext fun j ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg ‖v j‖)).mp h0.symm j (Finset.mem_univ _)))
      have := hv.2
      simp [he,directionTotal] at this
    have hh : H * matrixSquareMass A ≤ W * directionMatrix A v := by
      rw [directionMatrix,← mul_div_assoc,le_div_iff₀ ht]
      exact hv.2.le
    have hm := mul_le_mul_of_nonneg_right hh
      (mul_nonneg (show 0 ≤ directionTilt W b v from (Real.exp_pos _).le) (directionLinear_nonneg d v))
    linarith
  · rw [indicator_of_notMem hv,mul_zero,mul_zero]
    exact zero_le

end NHBandPoisson
