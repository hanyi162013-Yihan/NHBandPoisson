module

public import NHBandPoisson.CrossoverScalarWickFilter
public import NHBandPoisson.StandardGaussianProductSupTail

/-! The largest local Gaussian increment in the regular scalar
reference tends to zero at bounded aspect ratio. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

theorem abs_crossoverFilteredInnovation_le_sup {L : ℕ} (e : Equiv.Perm (Fin L))
    (S : Finset ℕ) (w : ℕ → ℝ) (x : Fin L → ℝ) (i : Fin L) :
    |crossoverFilteredInnovation e S w x i|≤(∑ j ∈ S, |w j|)*‖x‖ := by
  unfold crossoverFilteredInnovation
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm _ _) (abs_nonneg _)

theorem tendsto_measureReal_crossoverFilteredGaussian_increment_tail
    (L : ℕ → ℕ) (W t : ℕ → ℝ) (w : ℕ → ℕ → ℝ) {A B ε : ℝ}
    (hW : Tendsto W atTop atTop) (hA : 0≤A) (hB : 0≤B) (hε : 0<ε)
    (hAspect : ∀ᶠ n in atTop, (L n:ℝ)≤A*W n)
    (hWts : ∀ᶠ n in atTop, (∑ j ∈ Finset.range (L n), |w n j|)≤B)
    (ht : Tendsto t atTop (𝓝 0)) :
    let e (n : ℕ) := (finRotate (L n)).symm
    let y (n : ℕ) (x : Fin (L n) → ℝ) (i : Fin (L n)) :=
      (Real.sqrt (W n))⁻¹*crossoverFilteredInnovation (e n) (Finset.range (L n)) (w n) x i+t n
    Tendsto (fun n ↦ (Measure.pi (fun _ : Fin (L n) ↦ gaussianReal 0 1)).real
      {x | ∃ i, ε < |y n x i| }) atTop (𝓝 0) := by
  intro e y
  let c := ε/(2*(B+1))
  have hc : 0<c := by unfold c; positivity
  let K := 3*A/c^4
  have hK : 0≤K := by unfold K; positivity
  have hUpper := (tendsto_inv_atTop_zero.comp hW).const_mul K
  rw [mul_zero] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  have ht' := ht.abs.eventually_lt_const (show |(0:ℝ)|<ε/2 by simpa only [abs_zero] using half_pos hε)
  filter_upwards [hW.eventually_gt_atTop 0,hAspect,hWts,ht'] with n hW₀ hL hP ht₀
  let z := Real.sqrt (W n)
  have hz : 0<z := Real.sqrt_pos.mpr hW₀
  have hSub : {x : Fin (L n) → ℝ | ∃ i, ε < |y n x i| } ⊆ {x | c*z<‖x‖} := by
    intro x hx
    obtain ⟨i,hi⟩ := hx
    change c*z<‖x‖
    apply lt_of_not_ge
    intro hNorm
    have hX := abs_crossoverFilteredInnovation_le_sup (e n) (Finset.range (L n)) (w n) x i
    have hBound : |crossoverFilteredInnovation (e n) (Finset.range (L n)) (w n) x i|≤B*(c*z) :=
      hX.trans (mul_le_mul hP hNorm (norm_nonneg _) hB)
    have hBc : B*c ≤ ε/2 := by
      unfold c
      calc
        _ ≤ (B+1)*(ε/(2*(B+1))) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
        _ = _ := by field_simp [show B+1≠0 by positivity]
    have h : |y n x i| ≤ B*c+|t n| := by
      change |z⁻¹*crossoverFilteredInnovation (e n) (Finset.range (L n)) (w n) x i+t n|≤_
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hz.le)]
      refine (mul_le_mul_of_nonneg_left hBound (inv_nonneg.mpr hz.le)).trans_eq ?_
      field_simp [hz.ne']
    exact hi.not_ge (by linarith only [h,hBc,ht₀])
  refine (measureReal_mono hSub).trans ((measureReal_standardGaussianProduct_norm_gt_le (L n)
    (mul_pos hc hz)).trans ?_)
  change 3*(L n:ℝ)/(c*z)^4 ≤ K*(W n)⁻¹
  have hZ : z^2=W n := Real.sq_sqrt hW₀.le
  calc
    _ ≤ 3*(A*W n)/(c*z)^4 := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by norm_num)) (by positivity)
    _ = _ := by
      unfold K
      rw [← hZ]
      field_simp [hz.ne',hc.ne']

end NHBandPoisson
