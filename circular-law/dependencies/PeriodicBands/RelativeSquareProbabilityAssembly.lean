module

public import PeriodicBands.PivotRelativeLogDetAssembly
public import PeriodicBands.RelativeInverseVolumeUniformOutside

/-! # The relative square event is contained in three explicit exceptional events -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

theorem relative_square_probability_assembly {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {N r s : ℕ} (hDim : r + s = N)
    (K : Matrix (Fin r) (Fin r) ℂ) (E : Matrix (Fin s) (Fin s) ℂ)
    (X : Matrix (Fin r) (Fin s) ℂ) (Y : Matrix (Fin s) (Fin r) ℂ)
    (H : Ω → Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ)
    (Z : Ξ → Matrix (Fin s) (Fin s) ℂ) (hZ : Measurable Z)
    (Good : Set Ω) (hGood : MeasurableSet Good)
    (hK : IsUnit K)
    (hBalance : graphLogVolume (lowerBlockShear Y * Matrix.fromBlocks K 0 0 E * upperBlockShear X) ≤
      Real.log ‖K.det‖ + graphLogVolume E + 5 * N * Real.log 2)
    {C₀ C₁ noise correction pOutside pInverse pNoise : ℝ}
    (hSmall : ∀ ω ∈ Good, ‖K⁻¹ * (H ω).submatrix Sum.inl Sum.inl‖ ≤ 1 / 2)
    (hCorrection : ∀ ω ∈ Good, graphLogVolume (pivotExposedCorrection K X Y (H ω)) ≤ correction * N)
    (hOutside : μ.real Goodᶜ ≤ pOutside)
    (hInverse : (μ.prod ν).real {z | z.1 ∈ Good ∧
      (¬IsUnit (Z z.2 + (E + pivotExposedCorrection K X Y (H z.1))) ∨
        C₀ * N + C₁ * (1 + Real.log N) / N *
          graphLogVolume (lowerBlockShear Y * Matrix.fromBlocks K 0 0 E * upperBlockShear X) <
          graphLogVolume (Z z.2 + (E + pivotExposedCorrection K X Y (H z.1)))⁻¹)} ≤ pInverse)
    (hNoise : ν.real {x | noise * N < graphLogVolume (Z x)} ≤ pNoise) :
    (μ.prod ν).real {z | ¬IsUnit
      (lowerBlockShear Y * Matrix.fromBlocks K 0 0 E * upperBlockShear X + H z.1 + Matrix.fromBlocks 0 0 0 (Z z.2)) ∨
      Real.log ‖(lowerBlockShear Y * Matrix.fromBlocks K 0 0 E * upperBlockShear X + H z.1 +
          Matrix.fromBlocks 0 0 0 (Z z.2)).det‖ <
        (1 - C₁ * (1 + Real.log N) / N) *
          graphLogVolume (lowerBlockShear Y * Matrix.fromBlocks K 0 0 E * upperBlockShear X) -
        (7 * Real.log 2 + Real.log 5 / 2 + noise + correction + C₀) * N} ≤ pOutside + pInverse + pNoise := by
  let Q := lowerBlockShear Y * Matrix.fromBlocks K 0 0 E * upperBlockShear X
  let T := fun z : Ω × Ξ => Q + H z.1 + Matrix.fromBlocks 0 0 0 (Z z.2)
  let S := fun z : Ω × Ξ => Z z.2 + (E + pivotExposedCorrection K X Y (H z.1))
  let invCutoff := C₀ * N + C₁ * (1 + Real.log N) / N * graphLogVolume Q
  let target := (1 - C₁ * (1 + Real.log N) / N) * graphLogVolume Q -
    (7 * Real.log 2 + Real.log 5 / 2 + noise + correction + C₀) * N
  let BadOutside : Set (Ω × Ξ) := {z | z.1 ∉ Good}
  let BadInverse : Set (Ω × Ξ) := {z | z.1 ∈ Good ∧ (¬IsUnit (S z) ∨ invCutoff < graphLogVolume (S z)⁻¹)}
  let BadNoise : Set (Ω × Ξ) := {z | noise * N < graphLogVolume (Z z.2)}
  have hSub : {z : Ω × Ξ | IsUnit (T z) ∧ target ≤ Real.log ‖(T z).det‖}ᶜ ⊆
      (BadOutside ∪ BadInverse) ∪ BadNoise := by
    intro z hz
    by_contra hNo
    have hω : z.1 ∈ Good := by
      by_contra h
      exact hNo (Or.inl (Or.inl h))
    have hNoInv : ¬(¬IsUnit (S z) ∨ invCutoff < graphLogVolume (S z)⁻¹) :=
      fun h => hNo (Or.inl (Or.inr ⟨hω, h⟩))
    have hS : IsUnit (S z) := by
      by_contra h
      exact hNoInv (Or.inl h)
    have hInv : graphLogVolume (S z)⁻¹ ≤ invCutoff := le_of_not_gt (fun h => hNoInv (Or.inr h))
    have hZBound : graphLogVolume (Z z.2) ≤ noise * N := le_of_not_gt (fun h => hNo (Or.inr h))
    obtain ⟨hUnit, hLog⟩ := pivot_relative_log_det_assembly K E (Z z.2) X Y (H z.1) hK (hSmall z.1 hω)
      hBalance hZBound (hCorrection z.1 hω) hS hInv
    have hrN : (r : ℝ) ≤ N := by exact_mod_cast (show r ≤ N by omega)
    have hsN : (s : ℝ) ≤ N := by exact_mod_cast (show s ≤ N by omega)
    have hR := mul_le_mul_of_nonneg_right hrN (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5))
    have hSLog := mul_le_mul_of_nonneg_right hsN (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    have hCost : 5 * N * Real.log 2 + (r : ℝ) / 2 * Real.log 5 + noise * N + correction * N +
        2 * (s : ℝ) * Real.log 2 + C₀ * N ≤
        (7 * Real.log 2 + Real.log 5 / 2 + noise + correction + C₀) * N := by nlinarith
    have hFinal : target ≤ Real.log ‖(T z).det‖ := by
      change (1 - C₁ * (1 + Real.log N) / N) * graphLogVolume Q -
        (7 * Real.log 2 + Real.log 5 / 2 + noise + correction + C₀) * N ≤ _
      change (1 - C₁ * (1 + Real.log N) / N) * graphLogVolume Q -
        (5 * N * Real.log 2 + (r : ℝ) / 2 * Real.log 5 + noise * N + correction * N +
          2 * (s : ℝ) * Real.log 2 + C₀ * N) ≤ Real.log ‖(T z).det‖ at hLog
      linarith
    exact hz ⟨hUnit, hFinal⟩
  have hOutsideProb : (μ.prod ν).real BadOutside ≤ pOutside := by
    have hMP : MeasurePreserving (Prod.fst : Ω × Ξ → Ω) (μ.prod ν) μ := measurePreserving_fst
    have hEq : (μ.prod ν).real (Prod.fst ⁻¹' Goodᶜ) = μ.real Goodᶜ :=
      congrArg ENNReal.toReal (hMP.measure_preimage hGood.compl.nullMeasurableSet)
    exact hEq.le.trans hOutside
  have hNoiseProb : (μ.prod ν).real BadNoise ≤ pNoise := by
    have hEvent : MeasurableSet {x | noise * N < graphLogVolume (Z x)} :=
      measurableSet_lt measurable_const (graphLogVolume_measurable.comp hZ)
    have hMP : MeasurePreserving (Prod.snd : Ω × Ξ → Ξ) (μ.prod ν) ν := measurePreserving_snd
    have hEq : (μ.prod ν).real (Prod.snd ⁻¹' {x | noise * N < graphLogVolume (Z x)}) =
        ν.real {x | noise * N < graphLogVolume (Z x)} :=
      congrArg ENNReal.toReal (hMP.measure_preimage hEvent.nullMeasurableSet)
    exact hEq.le.trans hNoise
  have hBound := (measureReal_mono (μ := μ.prod ν) (h₂ := measure_ne_top _ _) hSub).trans
    ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) le_rfl))
  have hSum := hBound.trans (add_le_add (add_le_add hOutsideProb hInverse) hNoiseProb)
  simpa only [Q, T, target, Set.compl_setOf, not_and_or, not_le] using hSum

end PeriodicBands
