module

public import NHBandPoisson.RevisedCoreSourceWindow
public import NHBandPoisson.RevisedCoreCompletion

/-! Conditional averaging over one Gaussian row. Keep the whole source
support in the denominator, so the ratio is exactly the quotient of
two window norms of the same inverse column. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem revisedCore_source_pinned (T : BandMatrix W n) (i : Site W n) (b : Fin n)
    (hd : T.det ≠ 0) (hm : (principalMinor T i).det ≠ 0) :
    ‖revisedCoreInverseWindow i b T‖ / ‖revisedCoreInverseWindow i i.1 T‖ =
    ‖revisedCoreWindow b (pinnedRowCandidate T 0 i)‖ /
      ‖revisedCoreWindow i.1 (pinnedRowCandidate T 0 i)‖ := by
  have h0 : shiftedBandMatrix T 0 = T := by simp [shiftedBandMatrix]
  have h := pinnedRowCandidate_eq_residual_smul_resolventColumn T 0 i
    (by rwa [h0]) (by rwa [h0])
  rw [h0] at h
  have hp : pinnedRowResidual T 0 i ≠ 0 := by
    intro hz
    have hi := congrFun h i
    simp [hz] at hi
  have he (a : Fin n) : revisedCoreWindow a (pinnedRowCandidate T 0 i) =
      pinnedRowResidual T 0 i • revisedCoreInverseWindow i a T := by
    rw [h]
    rfl
  rw [he,he,norm_smul,norm_smul,mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hp)]

theorem revisedCore_source_refresh {J : Type*} [Fintype J] (T : BandMatrix W n)
    (i : Site W n) (b : Fin n) (e : J ↪ Site W n) (x : J → ℂ)
    (hd : (addGaussianRow T i e x).det ≠ 0) (hm : (principalMinor T i).det ≠ 0) :
    ‖revisedCoreInverseWindow i b (addGaussianRow T i e x)‖ /
      ‖revisedCoreInverseWindow i i.1 (addGaussianRow T i e x)‖ =
    ‖revisedCoreWindow b (pinnedRowCandidate T 0 i)‖ /
      ‖revisedCoreWindow i.1 (pinnedRowCandidate T 0 i)‖ := by
  have he := shiftedPrincipalMinor_addGaussianRow T 0 i e x
  simp only [shiftedBandMatrix,zero_smul,sub_zero] at he
  rw [revisedCore_source_pinned _ _ _ hd (by rwa [he]),pinnedRowCandidate_addGaussianRow]

private theorem source_normalize (hW : 0 < W) (i : Site W n) (b : Fin n)
    (v : BandVector W n) :
    let S := revisedCoreSites (Function.Embedding.refl _) (b,i.2)
    let s : ℝ := 2 * (((6 * (W : ℝ≥0))⁻¹ : ℝ≥0) : ℝ)
    let U := ∑ j : AdjacentRowColumns OpenAdjacent i, ‖v j.val‖ ^ 2
    (Real.sqrt W)⁻¹ * ((1 + (1 - (1/2:ℝ))⁻¹) * (restrictedMass S v / (s*U)) ^ (1/2:ℝ)) =
      (3 * Real.sqrt 3) * (‖revisedCoreWindow b v‖ / ‖revisedCoreWindow i.1 v‖) := by
  intro S s U
  have hsInv : s⁻¹ = 3 * (W:ℝ) := by
    unfold s
    push_cast
    field_simp
    ring
  have hU : U = ‖revisedCoreWindow i.1 v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  have hS : restrictedMass S v = ‖revisedCoreWindow b v‖ ^ 2 := by
    unfold restrictedMass S revisedCoreSites
    rw [Finset.sum_map,EuclideanSpace.norm_sq_eq]
    rfl
  have he : restrictedMass S v / (s*U) = (3 * W) * (restrictedMass S v / U) := by
    rw [← hsInv]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he,hU,hS,show 1 + (1 - (1/2:ℝ))⁻¹ = 3 by norm_num,← Real.sqrt_eq_rpow,
    Real.sqrt_mul (by positivity : 0 ≤ 3*(W:ℝ)),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3),
    Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  have h : Real.sqrt (W:ℝ) ≠ 0 := by positivity
  generalize ‖revisedCoreWindow b v‖ / ‖revisedCoreWindow i.1 v‖ = t
  field_simp

theorem revisedCore_source_conditional (hW : 0 < W) (i : Site W n) (b : Fin n)
    (Q : BandMatrix W n) (hQ : (principalMinor Q i).det ≠ 0) :
    let e := Function.Embedding.subtype (fun j : Site W n ↦ OpenAdjacent i.1 j.1)
    (∫⁻ x, ENNReal.ofReal (revisedCoreNorm (Function.Embedding.refl _) i b 0
        (addGaussianRow Q i e x))
      ∂Measure.pi (fun _ : AdjacentRowColumns OpenAdjacent i ↦ entryLaw W)) ≤
      ENNReal.ofReal (3 * Real.sqrt 3) * ENNReal.ofReal
        (‖revisedCoreWindow b (pinnedRowCandidate Q 0 i)‖ /
          ‖revisedCoreWindow i.1 (pinnedRowCandidate Q 0 i)‖) := by
  intro e
  let S := revisedCoreSites (Function.Embedding.refl _) (b,i.2)
  have hm : (principalMinor (shiftedBandMatrix Q 0) i).det ≠ 0 := by
    simpa [shiftedBandMatrix] using hQ
  have hi : i ∈ Set.range e := ⟨⟨i,Or.inl rfl⟩,rfl⟩
  have h := lintegral_conditional_resolventColumn_le Q 0 i e hi hm S
    (by positivity : (0:ℝ≥0) < (6 * (W:ℝ≥0))⁻¹)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  simp_rw [revisedCore_window_normalization,entryLaw_eq_circularGaussian]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_of_nonneg_left h zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  exact congrArg ENNReal.ofReal (source_normalize hW i b (pinnedRowCandidate Q 0 i))

end NHBandPoisson
