module

public import NHBandPoisson.CoordinateWeightedProductSums

/-! The covariance of two weighted sums over independent blocks is
the covariance of the two within-block readouts times the weight overlap. -/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory

namespace NHBandPoisson

variable {J Ω : Type*} [Fintype J] [MeasurableSpace Ω]

set_option maxHeartbeats 1400000 in
theorem covariance_weightedProductSum (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w v : J → ℝ) {F G : Ω → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hF₂ : MemLp F 2 μ) (hG₂ : MemLp G 2 μ) :
    cov[weightedProductSum w F, weightedProductSum v G; Measure.pi (fun _ : J ↦ μ)] =
      (∑ j, w j * v j) * cov[F, G; μ] := by
  classical
  let ν := Measure.pi (fun _ : J ↦ μ)
  let X j (x : J → Ω) := w j * F (x j)
  let Y j (x : J → Ω) := v j * G (x j)
  have hMP (j : J) : MeasurePreserving (fun x : J → Ω ↦ x j) ν μ :=
    measurePreserving_eval _ j
  have hX j : MemLp (X j) 2 ν := (hF₂.comp_measurePreserving (hMP j)).const_mul _
  have hY j : MemLp (Y j) 2 ν := (hG₂.comp_measurePreserving (hMP j)).const_mul _
  have hInd : iIndepFun (fun j (x : J → Ω) ↦ x j) ν :=
    iIndepFun_pi (X := fun _ (x : Ω) ↦ x) (fun _ ↦ aemeasurable_id)
  have hPair (j k : J) : cov[X j, Y k; ν] = if k = j then w j * v j * cov[F, G; μ] else 0 := by
    by_cases he : k = j
    · subst k
      rw [ite_eq_left rfl]
      change cov[fun x : J → Ω ↦ w j * F (x j), fun x : J → Ω ↦ v j * G (x j); ν] = _
      rw [covariance_const_mul_left, covariance_const_mul_right, mul_assoc]
      have hMap := covariance_map_fun (μ := ν) (Z := fun x : J → Ω ↦ x j)
        hF.aestronglyMeasurable hG.aestronglyMeasurable (hMP j).aemeasurable
      rw [(hMP j).map_eq] at hMap
      rw [← hMap]
    · rw [ite_eq_right he]
      have h := (hInd.indepFun (Ne.symm he)).comp (hF.const_mul (w j)) (hG.const_mul (v k))
      exact h.covariance_eq_zero (hX j) (hY k)
  change cov[fun x ↦ ∑ j, X j x, fun x ↦ ∑ k, Y k x; ν] = _
  rw [covariance_fun_sum_fun_sum hX hY]
  simp only [hPair, Fintype.sum_ite_eq', Finset.sum_mul]

theorem covariance_coordinateWeightedProductSum {I : Type*} [Fintype I] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (w : I → J → ℝ) {F : Ω → EuclideanSpace ℝ I} (hF : Measurable F)
    (h₂ : ∀ i, MemLp (fun x ↦ (F x) i) 2 μ) (i k : I) :
    cov[fun u ↦ (coordinateWeightedProductSum w F u) i, fun u ↦ (coordinateWeightedProductSum w F u) k;
      Measure.pi (fun _ : J ↦ μ)] =
      (∑ j, w i j * w k j) * cov[fun x ↦ (F x) i, fun x ↦ (F x) k; μ] := by
  exact covariance_weightedProductSum μ (w i) (w k)
    ((PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).measurable.comp hF)
    ((PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) k).measurable.comp hF) (h₂ i) (h₂ k)

end NHBandPoisson
