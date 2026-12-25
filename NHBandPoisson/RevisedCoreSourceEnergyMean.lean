module

public import NHBandPoisson.RevisedCoreProjectiveBounds

/-! Estimate the mean energy before the exponential tilt. The mark
on the projective line is a linear form squared. Independent sign
changes reduce it to its diagonal part for every scalar energy test.
The zero spectrum in the coordinate bound makes the clipping inactive. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W m : ℕ}
local notation "J" => Fin m
local notation "V" => (J → ℂ)
local notation "μ" => directionGaussian J

theorem revisedCore_source_sign (d : V) (F : V → ℝ≥0∞) (hF : Measurable F)
    (hSign : ∀ s v, F (directionReflect s v) = F v) :
    (∫⁻ v, F v * ENNReal.ofReal (directionLinear d v) ∂μ) =
    ∫⁻ v, F v * ENNReal.ofReal (directionDiagonal d v) ∂μ := by
  let n := Fintype.card (J → Bool)
  let f (v : V) := F v * ENNReal.ofReal (directionLinear d v)
  have hf : Measurable f := hF.mul (measurable_directionLinear d).ennreal_ofReal
  have hn : (n:ℝ≥0∞) ≠ 0 := by unfold n; positivity
  have h (v : V) : ∑ s : J → Bool, f (directionReflect s v) =
      (n:ℝ≥0∞) * (F v * ENNReal.ofReal (directionDiagonal d v)) := by
    simp only [f,hSign,← Finset.mul_sum]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ directionLinear_nonneg _ _),
      direction_sign_linear,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,mul_left_comm]
  have he : (∫⁻ v, ∑ s : J → Bool, f (directionReflect s v) ∂μ) =
      (n:ℝ≥0∞) * ∫⁻ v, f v ∂μ := by
    rw [lintegral_finsetSum (f:=fun s v ↦ f (directionReflect s v)) _
      (fun s _ ↦ hf.comp (directionReflect_law s).measurable)]
    simp_rw [(directionReflect_law _).lintegral_comp hf]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply (ENNReal.mul_right_inj hn (ENNReal.natCast_ne_top _)).mp
  rw [← he]
  simp_rw [h]
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]

theorem revisedCore_source_mark_finite (d : V) :
    (∫⁻ v, ENNReal.ofReal (directionDiagonal d v) ∂μ) ≠ ⊤ := by
  have hu (v : V) : directionDiagonal d v ≤ directionTotal d := by
    have h0 : 0≤directionTotal d := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rcases eq_or_lt_of_le (show 0≤directionTotal v from Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      with hz | hv
    · simp [directionDiagonal,directionAverage,← hz,h0]
    refine (div_le_iff₀ hv).mpr ?_
    rw [show directionTotal v = ∑ j, ‖v j‖^2 from rfl,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f:=fun i ↦ ‖d i‖^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
      (sq_nonneg _)
  apply ne_of_lt
  refine lt_of_le_of_lt (lintegral_mono (fun v ↦ ENNReal.ofReal_le_ofReal (hu v))) ?_
  rw [lintegral_const,measure_univ,mul_one]
  exact ENNReal.ofReal_lt_top

theorem revisedCore_source_energy_mean (b : J → ℝ) (d : V) (hb : ∀ i, 0 ≤ b i)
    (hw : W ≤ m+1) (ht : ∑ i,b i ≤ (W:ℝ)/128) :
    (∫⁻ v, ENNReal.ofReal ((W:ℝ)*directionAverage b v*directionDiagonal d v) ∂μ) ≤
      ENNReal.ofReal ((W:ℝ)/8) * ∫⁻ v, ENNReal.ofReal (directionDiagonal d v) ∂μ := by
  let F (i : J) (v : V) := (W:ℝ)*directionShare v i*directionDiagonal d v
  let Z := ∫⁻ v, ENNReal.ofReal (directionDiagonal d v) ∂μ
  have hm (i : J) : Measurable (F i) :=
    (measurable_const.mul (measurable_directionShare i)).mul (measurable_directionDiagonal d)
  have hp (i : J) (v : V) : 0 ≤ F i v :=
    mul_nonneg (by unfold directionShare directionTotal; positivity) (directionDiagonal_nonneg d v)
  have hF (i : J) : (∫⁻ v, ENNReal.ofReal (F i v) ∂μ) ≤ ENNReal.ofReal 16 * Z := by
    have h := directionGaussian_coordinate (W:=W) zero_lt_one le_rfl (fun _ : J ↦ 0)
      (fun j ↦ ‖d j‖^2) (fun _ ↦ le_rfl) (fun _ ↦ sq_nonneg _)
      (by simpa only [Fintype.card_fin] using hw) i
    have hzero (v : V) : directionAverage (fun _ ↦ 0) v = 0 := by simp [directionAverage]
    simpa only [hzero,sub_self,le_refl,ite_true,directionTilt,mul_zero,Real.exp_zero,one_mul,
      directionBound,one_pow,div_one,F,Z,directionDiagonal] using h
  have he (v : V) : (W:ℝ)*directionAverage b v*directionDiagonal d v = ∑ i, b i*F i v := by
    have hb' : directionAverage b v = ∑ i,b i * directionShare v i := by
      simp only [directionAverage,directionShare,← mul_div_assoc,← Finset.sum_div]
    rw [hb',Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by unfold F; ring
  simp_rw [he]
  refine (direction_sum_bound μ b F hb hm hp _ hF).trans ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ ↦ hb _)]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith only [ht])) zero_le

end NHBandPoisson
