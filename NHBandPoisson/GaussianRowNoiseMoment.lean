module

public import NHBandPoisson.IntervalGaussianRow

/-! The coefficients of the conditioned-row Lipschitz bound have
polynomial moments under the independent Gaussian noise. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

theorem lintegral_entryLaw_norm_rpow_le_two {W : ℕ} (hW : 0<W) {s : ℝ} (hs : 0≤s) (hs' : s≤2) :
    (∫⁻ z, ENNReal.ofReal (‖z‖^s) ∂entryLaw W)≤2 := by
  let F (z : ℂ) := ENNReal.ofReal (‖z‖^2)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (measurable_norm.pow_const 2)
  have hW1 : (1:ℝ)≤W := by exact_mod_cast hW
  have hSq : (∫⁻ z, F z ∂entryLaw W)≤1 := by
    rw [lintegral_entryLaw_norm_sq,← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    simp only [NNReal.coe_inv,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_ofNat]
    rw [← div_eq_mul_inv]
    exact (div_le_one₀ (by positivity)).mpr (by linarith)
  calc
    _ ≤ ∫⁻ z, (1:ℝ≥0∞)+F z ∂entryLaw W := by
      apply lintegral_mono
      intro z
      change ENNReal.ofReal (‖z‖^s) ≤ 1+ENNReal.ofReal (‖z‖^2)
      rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      by_cases hz : ‖z‖≤1
      · exact (Real.rpow_le_one (norm_nonneg _) hz hs).trans (le_add_of_nonneg_right (sq_nonneg _))
      · have h := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hz) hs'
        rw [Real.rpow_two] at h
        exact h.trans (le_add_of_nonneg_left zero_le_one)
    _ = 1 + ∫⁻ z, F z ∂entryLaw W := by
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
    _ ≤ 2 := (add_le_add (show (1:ℝ≥0∞)≤1 from le_rfl) hSq).trans_eq (by norm_num)

theorem card_boxRowColumns_le_of_neighbors {W ℓ : ℕ}
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (a : Site W ℓ)
    (hCard : (minorBlockNeighbors R a.1).card≤2) :
    Fintype.card (BoxRowColumns (fun p : Site W ℓ × Site W ℓ ↦ R p.1.1 p.2.1) a)≤3*W+1 := by
  let I := BoxRowColumns (fun p : Site W ℓ × Site W ℓ ↦ R p.1.1 p.2.1) a
  let S := activeMinorSites R a
  let f (x : I) : Option ↑S :=
    if h : x.val=a then none else some ⟨⟨x.val,h⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property⟩⟩
  have hInj : Function.Injective f := by
    intro x y h
    by_cases hx : x.val=a <;> by_cases hy : y.val=a
    · exact Subtype.ext (hx.trans hy.symm)
    · simp only [f,dite_eq_left hx,dite_eq_right hy,reduceCtorEq] at h
    · simp only [f,dite_eq_right hx,dite_eq_left hy,reduceCtorEq] at h
    · simp only [f,dite_eq_right hx,dite_eq_right hy] at h
      exact Subtype.ext (congrArg (fun v : ↑S ↦ v.val.val) (Option.some.inj h))
  have h := Fintype.card_le_of_embedding (⟨f,hInj⟩ : I ↪ Option ↑S)
  rw [Fintype.card_option,Fintype.card_coe] at h
  exact h.trans (Nat.add_le_add_right (card_activeMinorSites_le R a hCard) _)

theorem lintegral_gaussianRowNoiseEnvelope_le {I J : Type*} [Fintype I] [Fintype J]
    {W : ℕ} (hW : 0<W) (e : I → J) (z : ℂ) (hz : ‖z‖≤1)
    {s : ℝ} (hs : 0<s) (hs' : s≤1) :
    (∫⁻ ξ, ENNReal.ofReal ((4*(∑ j : I, ‖ξ (e j)‖)+3*‖z‖)^s)
      ∂Measure.pi (fun _ : J ↦ entryLaw W)) ≤ ((8*Fintype.card I : ℕ) : ℝ≥0∞)+3 := by
  let μ := Measure.pi (fun _ : J ↦ entryLaw W)
  let F (j : I) (ξ : J → ℂ) := ENNReal.ofReal (‖ξ (e j)‖^s)
  have hNorm : Measurable (fun v : ℂ ↦ ENNReal.ofReal (‖v‖^s)) :=
    ENNReal.measurable_ofReal.comp ((measurable_realRpow_const s).comp measurable_norm)
  have hF (j : I) : Measurable (F j) := hNorm.comp (measurable_pi_apply (e j))
  have hT (j : I) : (∫⁻ ξ, F j ξ ∂μ)≤2 := by
    exact ((measurePreserving_eval (μ := fun _ : J ↦ entryLaw W) (e j)).lintegral_comp hNorm).trans_le
      (lintegral_entryLaw_norm_rpow_le_two hW hs.le (by linarith))
  have hSum : Measurable (fun ξ ↦ ∑ j, F j ξ) :=
    Finset.measurable_fun_sum _ fun j _ ↦ hF j
  calc
    _ ≤ ∫⁻ ξ, (4:ℝ≥0∞)*(∑ j, F j ξ)+3 ∂μ := by
      apply lintegral_mono
      intro ξ
      push_cast
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ Real.rpow_nonneg (norm_nonneg (ξ (e j))) _),
        ← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),
        ← ENNReal.ofReal_ofNat,← ENNReal.ofReal_add (by positivity) (by norm_num : (0:ℝ)≤3)]
      apply ENNReal.ofReal_le_ofReal
      let L := ∑ j : I, ‖ξ (e j)‖
      have hL : 0≤L := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have h₄ : (4:ℝ)^s≤4 := Real.rpow_le_self_of_one_le (by norm_num) hs'
      have h₃ : (3:ℝ)^s≤3 := Real.rpow_le_self_of_one_le (by norm_num) hs'
      have hz' : ‖z‖^s≤1 := Real.rpow_le_one (norm_nonneg _) hz hs.le
      have hsL := real_finset_sum_rpow_le Finset.univ (fun j : I ↦ ‖ξ (e j)‖)
        (fun _ _ ↦ norm_nonneg _) hs hs'
      refine (real_add_rpow_le_sum (by positivity : 0≤4*L) (by positivity : 0≤3*‖z‖) hs hs').trans ?_
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4) hL,Real.mul_rpow (by norm_num : (0:ℝ)≤3) (norm_nonneg _)]
      exact add_le_add (mul_le_mul h₄ hsL (Real.rpow_nonneg hL _) (by norm_num))
        ((mul_le_mul h₃ hz' (Real.rpow_nonneg (norm_nonneg _) _) (by norm_num)).trans_eq (mul_one _))
    _ = 4*(∑ j, ∫⁻ ξ, F j ξ ∂μ)+3 := by
      rw [lintegral_add_right _ measurable_const,lintegral_const_mul 4 hSum,
        lintegral_finsetSum _ (fun j _ ↦ hF j),lintegral_const,measure_univ,mul_one]
    _ ≤ 4*(∑ _j : I, (2:ℝ≥0∞))+3 :=
      add_le_add (mul_le_mul_right (Finset.sum_le_sum fun j _ ↦ hT j) _) le_rfl
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
      ring

end NHBandPoisson
