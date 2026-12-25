module

public import NHBandPoisson.PhaseTensorParameter

/-! Interpolation of the dimension-free estimate back to dilation one. -/

@[expose] public section

open MeasureTheory Set
open scoped TensorProduct

namespace NHBandPoisson

noncomputable def phaseRealInterpolationConstant (D : ℕ) : ℝ :=
  (8*((D:ℝ)+1))^D*(2*((D:ℝ)+1)^2)

theorem norm_sum_phaseTensorPrefixMaps_one_le (D n : ℕ)
    (a : Fin n → ℝ) (ha : ∀ j, 0≤a j) (v : Fin n → ℂ)
    (x : phaseTensorProduct n a) (hx : x∈phaseTensorPositivePolynomialRange D n a) :
    ‖∑ i, v i • phaseTensorPrefixMaps D 1 n a ha i x‖≤phaseRealInterpolationConstant D*
      Real.sqrt (3*(∑ i, ‖v i‖^2*phaseDilationSquareBound D (a i)))*‖x‖ := by
  let s := ∑ i, ‖v i‖^2*phaseDilationSquareBound D (a i)
  let B := Real.sqrt (3*s)*‖x‖
  let J := Icc (-2:ℝ) (-1)
  have hs : 0≤s := Finset.sum_nonneg (fun i _ ↦
    mul_nonneg (sq_nonneg _) (phaseDilationSquareBound_nonneg D (ha i)))
  have hB : 0≤B := by dsimp [B]; positivity
  obtain ⟨p,hp⟩ := exists_sum_phaseTensorPrefixMaps_eq_vectorPolynomialEval D n a ha v x
  have hU (t : ℝ) (ht : t∈J) : ‖vectorPolynomialEval p (t:ℂ)‖≤B := by
    rw [← hp (t:ℂ)]
    apply (sq_le_sq₀ (norm_nonneg _) hB).mp
    have ht₀ : t≤0 := ht.2.trans (by norm_num)
    have ht₂ : ‖(t:ℂ)‖≤2 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos ht₀]; linarith [ht.1]
    calc
      _ ≤ (1-t)*s*‖x‖^2 := sq_norm_sum_phaseTensorPrefixMaps_le D ht₀ ht₂ n a ha v x hx
      _ ≤ B^2 := by
        dsimp [B]
        rw [mul_pow,Real.sq_sqrt (by positivity : 0≤3*s)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith [ht.1]) hs) (sq_nonneg _)
  have hVol : (volume : Measure ℝ).real J = 1 := by
    norm_num [J,Measure.real,Real.volume_Icc]
  have hI : (∫ t in J, ‖vectorPolynomialEval p (t:ℂ)‖)≤B := by
    calc
      _ ≤ ∫ _ in J, B := by
        apply setIntegral_mono_on
          (((continuous_vectorPolynomialEval p).comp Complex.continuous_ofReal).norm.continuousOn.integrableOn_compact
            isCompact_Icc) (integrableOn_const (by simp [J,Real.volume_Icc])) measurableSet_Icc
        exact hU
      _ = B := by rw [setIntegral_const,hVol,one_smul]
  have hE : ‖vectorPolynomialEval p 1‖≤phaseRealInterpolationConstant D*
      ∫ t in J, ‖vectorPolynomialEval p (t:ℂ)‖ := by
    have h := norm_vectorPolynomialEval_le_integral_realInterval p (u := -2) (v := -1)
      (by norm_num) (by norm_num) (by norm_num) 1 (by simp)
    norm_num [phaseRealInterpolationConstant] at h ⊢
    exact h
  rw [hp 1]
  simpa only [B,mul_assoc] using hE.trans
    (mul_le_mul_of_nonneg_left hI (by unfold phaseRealInterpolationConstant; positivity))

end NHBandPoisson
