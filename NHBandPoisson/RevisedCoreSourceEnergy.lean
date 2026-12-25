module

public import NHBandPoisson.RevisedCoreSourceEnergyMean

/-! The exponential tilt decreases the relative weight of high energies.
At the threshold 1/2 compare both sides to the constant tilt exp(-W/2),
so that a first moment bound before tilting suffices. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W m : ℕ}
local notation "J" => Fin m
local notation "V" => (J → ℂ)
local notation "μ" => directionGaussian J

private theorem source_threshold {w E D : ℝ} (hw : 0 ≤ w) (he : 0 ≤ E) (hd : 0 ≤ D) :
    ENNReal.ofReal w * (if 1/2 < E then ENNReal.ofReal (Real.exp (-w*E)*D) else 0) +
      ENNReal.ofReal (w/4*Real.exp (-w*(1/2))) * ENNReal.ofReal D ≤
    ENNReal.ofReal (w/4) * ENNReal.ofReal (Real.exp (-w*E)*D) +
      ENNReal.ofReal (2*Real.exp (-w*(1/2))) * ENNReal.ofReal (w*E*D) := by
  let C := Real.exp (-w*(1/2))
  let T := Real.exp (-w*E)
  have hC : 0 ≤ C := Real.exp_nonneg _
  have hT : 0 ≤ T := Real.exp_nonneg _
  have h : (if 1/2 < E then T else 0) + C/4 ≤ T/4 + 2*C*E := by
    split
    · rename_i h
      have hu : T ≤ C := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h.le (neg_nonpos.mpr hw))
      linarith only [hu,mul_le_mul_of_nonneg_left h.le hC]
    · rename_i h
      have hu : C ≤ T :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_not_gt h) (neg_nonpos.mpr hw))
      linarith only [hu,mul_nonneg hC he]
  have hi : 0 ≤ (if 1/2<E then T else 0) := by split <;> first | exact hT | exact le_rfl
  rw [show (if 1/2<E then ENNReal.ofReal (Real.exp (-w*E)*D) else 0) =
          ENNReal.ofReal ((if 1/2<E then T else 0)*D) by split <;> simp [T],
    ← ENNReal.ofReal_mul hw,← ENNReal.ofReal_mul (by positivity : 0 ≤ w/4*C),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ w/4),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*C),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hw hd)]

theorem revisedCore_source_energy_diagonal (b : J → ℝ) (d : V) (hb : ∀ i, 0 ≤ b i)
    (hw : W ≤ m+1) (hW : 4 ≤ W) (ht : ∑ i, b i ≤ (W:ℝ)/128) :
    (∫⁻ v in {v | 1/2 < directionAverage b v},
      ENNReal.ofReal (directionTilt W b v*directionDiagonal d v) ∂μ) ≤
    ENNReal.ofReal (1/4) * ∫⁻ v, ENNReal.ofReal (directionTilt W b v*directionDiagonal d v) ∂μ := by
  let S := {v : V | 1/2 < directionAverage b v}
  let P (v : V) := ENNReal.ofReal (directionTilt W b v * directionDiagonal d v)
  let D (v : V) := ENNReal.ofReal (directionDiagonal d v)
  let R (v : V) := ENNReal.ofReal (W * directionAverage b v * directionDiagonal d v)
  let C := Real.exp (-(W:ℝ)*(1/2))
  have hP : Measurable P :=
    ((measurable_directionTilt b).mul (measurable_directionDiagonal d)).ennreal_ofReal
  have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_directionAverage b)
  have hI : (∫⁻ v, ENNReal.ofReal W * S.indicator P v + ENNReal.ofReal (W/4*C) * D v ∂μ) ≤
      ∫⁻ v, ENNReal.ofReal (W/4) * P v + ENNReal.ofReal (2*C)*R v ∂μ := by
    apply lintegral_mono
    intro v
    have he : 0 ≤ directionAverage b v := div_nonneg
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hb i) (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    simp only [Set.indicator,S,mem_ofPred_eq]
    exact source_threshold (Nat.cast_nonneg W) he (directionDiagonal_nonneg d v)
  rw [lintegral_add_left (show Measurable (fun v ↦ ENNReal.ofReal W * S.indicator P v) from
      measurable_const.mul (hP.indicator hS)),
    lintegral_add_left (show Measurable (fun v ↦ ENNReal.ofReal (W/4) * P v) from
      measurable_const.mul hP),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_indicator hS] at hI
  have hSmall : ENNReal.ofReal (2*C) * (∫⁻ v, R v ∂μ) ≤
      ENNReal.ofReal (W/4*C) * (∫⁻ v, D v ∂μ) := by
    refine (mul_le_mul_of_nonneg_left (revisedCore_source_energy_mean b d hb hw ht) zero_le).trans_eq ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul (by unfold C; positivity),
      show 2*C*((W:ℝ)/8)=W/4*C by ring]
  have hw' : 0 < W := by omega
  apply (ENNReal.mul_le_mul_iff_right (by positivity : ENNReal.ofReal W ≠ 0) ENNReal.ofReal_ne_top).mp
  rw [← mul_assoc,← ENNReal.ofReal_mul (Nat.cast_nonneg W),show (W:ℝ)*(1/4)=W/4 by ring]
  exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (revisedCore_source_mark_finite d))).mp (hI.trans (add_le_add le_rfl hSmall))

/-- A small trace controls the source energy under the translated row law. -/
theorem DirectionSpectrum.revisedCore_energy_markov {p : Fin m} {M : DirectionArray p}
    {b : Fin m → ℝ} (h : DirectionSpectrum W M b) (hb : ∀ i, 0 ≤ b i)
    (hw : W ≤ m+1) (hW : 4 ≤ W) (ht : ∑ i, b i ≤ (W:ℝ)/128) :
    directionArrayLaw p {Z | 1/2 < directionAverage b (directionNull (Z+M))} ≤
      ENNReal.ofReal (1/4) := by
  let S := {v : V | 1/2 < directionAverage b v}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_directionAverage b)
  have hs (z : ℂ) (hz : z ≠ 0) (v : V) : z • v ∈ S ↔ v ∈ S := by
    simp only [S,mem_ofPred_eq,revisedCore_average_complex b z hz]
  rw [← one_mul (directionArrayLaw p _)]
  refine h.revisedCore_event S hS hs (by simp) ENNReal.ofReal_ne_top ?_
  intro d
  rw [one_mul]
  let F := S.indicator (fun v ↦ ENNReal.ofReal (directionTilt W b v))
  have hF : Measurable F := (measurable_directionTilt b).ennreal_ofReal.indicator hS
  have hr (s : J → Bool) (v : V) : F (directionReflect s v) = F v := by
    simp only [F,Set.indicator,S,mem_ofPred_eq,directionTilt,directionReflect_average]
  have he (g : V → ℝ) : (∫⁻ v in S, ENNReal.ofReal (directionTilt W b v * g v) ∂μ) =
      ∫⁻ v, F v * ENNReal.ofReal (g v) ∂μ := by
    rw [← lintegral_indicator hS]
    apply lintegral_congr
    intro v
    by_cases hv : v ∈ S <;>
      simp [F,hv,ENNReal.ofReal_mul (show 0 ≤ directionTilt W b v from Real.exp_nonneg _)]
  calc
    _ = ∫⁻ v in S, ENNReal.ofReal (directionTilt W b v * directionDiagonal d v) ∂μ :=
        (he (directionLinear d)).trans
          ((revisedCore_source_sign d F hF hr).trans (he (directionDiagonal d)).symm)
    _ ≤ _ := (revisedCore_source_energy_diagonal b d hb hw hW ht).trans
      (mul_le_mul_of_nonneg_left (direction_diagonal_mass b d) zero_le)

end NHBandPoisson
