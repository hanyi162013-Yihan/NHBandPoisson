module

public import NHBandPoisson.CrossoverCompactBridgeQuarticMoments
public import NHBandPoisson.GinibreAngularHeatDensityRatio

/-! The compact real likelihood correction has all fixed absolute
moments on its chart at every bounded positive critical time. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)

set_option maxHeartbeats 3200000 in
theorem exists_crossoverCompactBridge_absoluteLikelihood_le (k : ℕ) (hk : 0<k)
    {TMin TMax : ℝ} (hMin : 0<TMin) (hTimes : TMin≤TMax) {A K P : ℝ}
    (hK : 0<K) (hP : 0<P) :
    ∃ t₀ δ C : ℝ, 0<t₀ ∧ 0<δ ∧ 0<C ∧ ∀ (τ W : ℝ),
      0<τ → τ≤t₀ → 0<W → W*τ≤A → ∀ l : ℕ, 1≤l →
      TMin≤(l+1:ℝ)*τ → (l+1:ℝ)*τ≤TMax →
      ∀ (ε : ℝ), ε≤δ → ∀ u : (Fin (l+1)→G[k])→ℝ,
      (∀ x, (∀ i, ginibreAngularStepEnergy (x i)<ε) →
        |u x|≤K*((l+1:ℝ)*τ+W*(∑ i, (ginibreAngularStepEnergy (x i))^2)+
          ∑ i, ginibreAngularStepEnergy (x i))) →
      (∀ x, (∃ i, ε≤ginibreAngularStepEnergy (x i)) → u x=0) →
      (∫⁻ x,ENNReal.ofReal (Real.exp (P*|u x|)) ∂ginibreSpectralHeatBridge k τ l)≤ENNReal.ofReal C := by
  let B := P*K*max 1 A
  have hB : 0<B := mul_pos (mul_pos hP hK) (zero_lt_one.trans_le (le_max_left _ _))
  obtain ⟨T,δ,D,hT,hδ,hD,H⟩ := exists_crossoverCompactBridge_quartic_le k hk hMin hTimes B hB
  have hMax : 0<TMax := hMin.trans_le hTimes
  let C := Real.exp (P*K*TMax)*(1+D*TMax)
  refine ⟨T,δ,C,hT,hδ,by unfold C; positivity,?_⟩
  intro τ W hτ hτT hW hWA l hl hLo hHi ε hεδ u hInside hOutside
  let v := ginibreQuarticStepExponent (k:=k) τ⁻¹ B δ
  let ν := ginibreSpectralHeatBridge k τ l
  let b := P*K*TMax
  have hb : 0≤b := by unfold b; positivity
  have hWinv : W≤A*τ⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hτ).mpr hWA
  have hK₁ : P*K≤B := le_mul_of_one_le_right (by positivity) (le_max_left _ _)
  have hK₂ : P*K*W≤B*τ⁻¹ := calc
    _ ≤ (P*K)*(A*τ⁻¹) := mul_le_mul_of_nonneg_left hWinv (by positivity)
    _ = (P*K*A)*τ⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) (inv_nonneg.mpr hτ.le)
  have hv (a : G[k]) : 0≤v a :=
    ginibreQuarticStepExponent_nonneg _ _ _ (inv_nonneg.mpr hτ.le) hB.le a
  have hMajor (x : Fin (l+1)→G[k]) : P*|u x|≤b+∑ i,v (x i) := by
    by_cases hx : ∀ i, ginibreAngularStepEnergy (x i)<ε
    · let E (i : Fin (l+1)) := ginibreAngularStepEnergy (x i)
      have hOne (i : Fin (l+1)) : P*K*(W*(E i)^2+E i)≤v (x i) := by
        have hCut : ginibreAngularStepEnergy (x i)≤δ := (hx i).le.trans hεδ
        have hRead : v (x i)=B*(τ⁻¹*(E i)^2+E i) := by
          unfold v ginibreQuarticStepExponent
          rw [ite_eq_left hCut]
        simp only [hRead,mul_add,← mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_right hK₂ (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hK₁ (ginibreAngularStepEnergy_nonneg _))
      calc
        _ ≤ P*(K*((l+1:ℝ)*τ+W*(∑ i,(E i)^2)+∑ i,E i)) :=
          mul_le_mul_of_nonneg_left (hInside x hx) hP.le
        _ = (P*K)*((l+1:ℝ)*τ)+∑ i,P*K*(W*(E i)^2+E i) := by
          simp_rw [mul_add,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
          ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hHi (by positivity))
          (Finset.sum_le_sum fun i _ ↦ hOne i)
    · have hBad : ∃ i, ε≤ginibreAngularStepEnergy (x i) := by
        simpa only [not_forall,not_lt] using hx
      simpa only [hOutside x hBad,abs_zero,mul_zero] using
        add_nonneg hb (Finset.sum_nonneg fun i _ ↦ hv (x i))
  let F (x : Fin (l+1)→G[k]) := ENNReal.ofReal (Real.exp (∑ i,v (x i)))
  have hF : Measurable F := ((Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_ginibreQuarticStepExponent _ _ _).comp (measurable_pi_apply i)).exp).ennreal_ofReal
  calc
    _ ≤ ∫⁻ x,ENNReal.ofReal (Real.exp b)*F x ∂ν := by
      apply lintegral_mono
      intro x
      dsimp only [F]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg b),← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hMajor x))
    _ = ENNReal.ofReal (Real.exp b)*(∫⁻ x,F x ∂ν) := lintegral_const_mul _ hF
    _ ≤ ENNReal.ofReal (Real.exp b)*ENNReal.ofReal (1+D*((l+1:ℝ)*τ)) :=
      mul_le_mul' le_rfl (H τ hτ hτT l hl hLo hHi)
    _ ≤ ENNReal.ofReal C := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg b)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_left hHi hD.le)) (Real.exp_nonneg b))

end NHBandPoisson
