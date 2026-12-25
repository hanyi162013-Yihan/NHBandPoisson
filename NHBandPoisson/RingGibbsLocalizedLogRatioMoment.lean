module

public import NHBandPoisson.QuadraticRingEnergyLocalCubes
public import NHBandPoisson.GibbsConcentration

/-! Uniform scaled increment moments on the cube imply a bound
of order ring length divided by square root of width for the
mean absolute nonlinear log-weight correction there. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 5700000 in
theorem exists_lintegral_abs_ringGibbsLogRatio_restrictCube_le :
    ∃ C > (0:ℝ), ∀ {q W L r M : ℝ} (_hq : 0 ≤ q) (_hq' : q ≤ 1) (_hW : 0 < W)
      (_hL : 0 ≤ L) (_hr : r ≤ 1) (_hM : 0 ≤ M) {ℓ : ℕ}
      (μ : Measure (RingIncrements ℓ)) (H : RingIncrements ℓ → ℝ)
      (_hLip : ∀ y z, H y-H z ≤ L*∑ i, |y.val i-z.val i|)
      (_hMom : ∀ j : Fin ℓ,
        (∫⁻ y in incrementCube ℓ r, ENNReal.ofReal (Real.exp (Real.sqrt W*|y.val j|)) ∂μ) ≤
          ENNReal.ofReal M),
      (∫⁻ y in incrementCube ℓ r, ENNReal.ofReal |ringGibbsLogRatio q W H y| ∂μ) ≤
        ENNReal.ofReal ((6*C+L)*M*((ℓ:ℝ)/Real.sqrt W)) := by
  obtain ⟨C,hC,hV⟩ := exists_abs_ringGibbsLogRatio_le_sum_cubes
  refine ⟨C,hC,?_⟩
  intro q W L r M hq hq' hW hL hr hM ℓ μ H hLip hMom
  let t := Real.sqrt W
  let B := (6*C+L)/t
  let A := incrementCube ℓ r
  let F (j : Fin ℓ) (y : RingIncrements ℓ) := Real.exp (t*|y.val j|)
  have ht : 0 < t := Real.sqrt_pos.mpr hW
  have ht₂ : t^2 = W := Real.sq_sqrt hW.le
  have hB : 0 ≤ B := by unfold B; positivity
  have hF (j : Fin ℓ) : Measurable (F j) := by
    have h : Continuous (fun y : RingIncrements ℓ ↦ y.val j) :=
      (continuous_apply j).comp continuous_subtype_val
    exact Real.continuous_exp.measurable.comp
      ((continuous_abs.measurable.comp h.measurable).const_mul t)
  have hE (j : Fin ℓ) : Measurable (fun y ↦ ENNReal.ofReal (F j y)) :=
    ENNReal.measurable_ofReal.comp (hF j)
  have hSum : Measurable (fun y ↦ ∑ j, ENNReal.ofReal (F j y)) :=
    Finset.measurable_sum _ fun j _ ↦ hE j
  have hTerm (y : RingIncrements ℓ) (j : Fin ℓ) :
      C*W*|y.val j|^3+L*|y.val j| ≤ B*F j y := by
    let x := t*|y.val j|
    have hx : 0 ≤ x := mul_nonneg ht.le (abs_nonneg _)
    have hPow := Real.pow_div_factorial_le_exp x hx 3
    norm_num [Nat.factorial] at hPow
    have hOne := Real.add_one_le_exp x
    have h₃ : C*x^3 ≤ 6*C*Real.exp x := by
      have h := mul_le_mul_of_nonneg_left hPow (show 0 ≤ 6*C by positivity)
      linarith only [h]
    have h₁ : L*x ≤ L*Real.exp x := mul_le_mul_of_nonneg_left (by linarith) hL
    have hEq : (C*W*|y.val j|^3+L*|y.val j|)*t = C*x^3+L*x := by
      rw [← ht₂]
      unfold x
      ring
    unfold B F
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ ht).mpr
    rw [hEq]
    exact (add_le_add h₃ h₁).trans_eq (by ring)
  refine (setLIntegral_mono (f:=fun y ↦ ENNReal.ofReal |ringGibbsLogRatio q W H y|)
    (g:=fun y ↦ ENNReal.ofReal B*∑ j, ENNReal.ofReal (F j y))
    (measurable_const.mul hSum)
    (fun y hy ↦ ?_)).trans ?_
  · have hY : ∀ j, |y.val j| ≤ 1 := fun j ↦ (show |y.val j| ≤ r from hy j).trans hr
    have h := hV q W L hq hq' hW.le H hLip y hY
    have hPoint := Finset.sum_le_sum (s:=Finset.univ) (fun j _ ↦ hTerm y j)
    simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hPoint
    have hFin (j : Fin ℓ) : 0 ≤ F j y := Real.exp_nonneg _
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hFin j),← ENNReal.ofReal_mul hB]
    exact ENNReal.ofReal_le_ofReal (h.trans hPoint)
  · rw [lintegral_const_mul _ hSum,lintegral_finsetSum _ (fun j _ ↦ hE j)]
    calc
      _ ≤ ENNReal.ofReal B*(∑ _ : Fin ℓ, ENNReal.ofReal M) := by
        gcongr
        exact hMom _
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hM),← ENNReal.ofReal_mul hB]
        congr 1
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,B]
        ring

end NHBandPoisson
