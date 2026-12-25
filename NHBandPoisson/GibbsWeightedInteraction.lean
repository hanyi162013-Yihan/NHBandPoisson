module

public import NHBandPoisson.GibbsCoordinateContraction

/-! A slowly varying positive weighting preserves coercivity of the
interaction sum. This is the weighted argument in Appendix E.2. -/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem phaseQuadraticEnergy_eq_sum (A : Matrix I I ℂ) (g : I → ℂ) :
    phaseQuadraticEnergy A g=∑ i, ∑ j, (conj (g i)*A i j*g j).re := by
  simp only [phaseQuadraticEnergy,Matrix.mulVec,dotProduct,Finset.mul_sum,Complex.re_sum,
    Pi.star_apply,mul_assoc]
  rfl

private theorem sum_norm_entry_mul_norm_le (A : Matrix I I ℂ) (u : I → ℝ) (hu : ∀ i, 0≤u i)
    (M : ℝ) (hRow : ∀ i, (∑ j, ‖A i j‖)≤M) (hCol : ∀ j, (∑ i, ‖A i j‖)≤M) :
    (∑ i, ∑ j, ‖A i j‖*u i*u j)≤M*∑ i, (u i)^2 := by
  have hPt (i j : I) : ‖A i j‖*u i*u j≤‖A i j‖*((u i)^2+(u j)^2)/2 := by
    have h := mul_le_mul_of_nonneg_left
      (show u i*u j≤((u i)^2+(u j)^2)/2 by nlinarith [sq_nonneg (u i-u j)]) (norm_nonneg (A i j))
    linarith only [h]
  have h₁ : (∑ i, ∑ j, ‖A i j‖*(u i)^2)≤M*∑ i, (u i)^2 := by
    simp_rw [← Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_right (hRow i) (sq_nonneg _))
  have h₂ : (∑ i, ∑ j, ‖A i j‖*(u j)^2)≤M*∑ j, (u j)^2 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_right (hCol j) (sq_nonneg _))
  calc
    _ ≤ ∑ i, ∑ j, ‖A i j‖*((u i)^2+(u j)^2)/2 :=
      Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum (fun j _ ↦ hPt i j))
    _ = ((∑ i, ∑ j, ‖A i j‖*(u i)^2)+(∑ i, ∑ j, ‖A i j‖*(u j)^2))/2 := by
      simp only [div_eq_mul_inv,add_mul,mul_add,Finset.sum_mul,Finset.sum_add_distrib]
    _ ≤ _ := by
      linarith only [h₁,h₂]

theorem weighted_phaseGibbsInteraction_lower (A : Matrix I I ℂ)
    (g : I → ℂ) (w : I → ℝ) (hw : ∀ i, 0≤w i)
    {c M θ ε : ℝ} (hθ : 0≤θ) (hε : 0≤ε)
    (hCoercive : ∀ x : I → ℂ, c*(∑ i, ‖x i‖^2)≤phaseQuadraticEnergy A x)
    (hRow : ∀ i, (∑ j, ‖A i j‖)≤M) (hCol : ∀ j, (∑ i, ‖A i j‖)≤M)
    (hDiff : ∀ i j, A i j≠0 → |w i-w j|≤θ*w j) :
    2*(c-θ*M-ε*M)*(∑ i, (w i)^2*‖g i‖^2)≤
      ∑ i, (w i)^2*phaseGibbsInteraction A ε g i := by
  let x (i : I) := (w i:ℂ)*g i
  let u (i : I) := w i*‖g i‖
  let S := ∑ i, (w i)^2*‖g i‖^2
  let B (i j : I) := (conj (g i)*A i j*g j).re
  have hU (i : I) : 0≤u i := mul_nonneg (hw i) (norm_nonneg _)
  have hNorm (i : I) : ‖x i‖=u i := by
    simp [x,u,norm_mul,Real.norm_eq_abs,abs_of_nonneg (hw i)]
  have hS : (∑ i, ‖x i‖^2)=S := by
    simp only [hNorm,u,mul_pow,S]
  have hQ : phaseQuadraticEnergy A x=∑ i, ∑ j, w i*w j*B i j := by
    rw [phaseQuadraticEnergy_eq_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [x,B]
    rw [map_mul,Complex.conj_ofReal,show (w i:ℂ)*conj (g i)*A i j*((w j:ℂ)*g j)=
      ((w i*w j:ℝ):ℂ)*(conj (g i)*A i j*g j) by push_cast; ring,Complex.re_ofReal_mul]
  have hB (i : I) : (conj (g i)*(A*ᵥg) i).re=∑ j, B i j := by
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,Complex.re_sum,B,mul_assoc]
  have hErr (i j : I) : w i*w j*B i j≤(w i)^2*B i j+θ*(‖A i j‖*u i*u j) := by
    by_cases h : A i j=0
    · simp [B,h]
    have hAbs : |B i j|≤‖g i‖*‖A i j‖*‖g j‖ := by
      dsimp [B]
      simpa only [norm_mul,Complex.norm_conj] using
        Complex.abs_re_le_norm (conj (g i)*A i j*g j)
    have h₀ : |w j-w i|≤θ*w j := by rw [abs_sub_comm]; exact hDiff i j h
    have hProd : |w j-w i| * w i * |B i j|≤θ*(‖A i j‖*u i*u j) := by
      calc
        _ ≤ θ*w j*w i*(‖g i‖*‖A i j‖*‖g j‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h₀ (hw i)) hAbs
            (abs_nonneg _) (mul_nonneg (mul_nonneg hθ (hw j)) (hw i))
        _ = _ := by dsimp [u]; ring
    have hErr : (w j-w i)*w i*B i j≤θ*(‖A i j‖*u i*u j) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (hw i)]
      exact hProd
    nlinarith only [hErr]
  have hNormSum : (∑ i, (u i)^2)=S := by simp only [u,mul_pow,S]
  have hC := hCoercive x
  rw [hS,hQ] at hC
  have hMain : c*S≤(∑ i, (w i)^2*(conj (g i)*(A*ᵥg) i).re)+θ*(M*S) := by
    refine hC.trans ((Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum (fun j _ ↦ hErr i j))).trans ?_)
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,← hB]
    apply add_le_add le_rfl
    have h := sum_norm_entry_mul_norm_le A u hU M hRow hCol
    rw [hNormSum] at h
    exact mul_le_mul_of_nonneg_left h hθ
  have hDiag : (∑ i, (w i)^2*(A i i).re*‖g i‖^2)≤M*S := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi : (A i i).re≤M :=
      ((Complex.re_le_norm _).trans
        (Finset.single_le_sum (fun j _ ↦ norm_nonneg (A i j)) (Finset.mem_univ i))).trans (hRow i)
    calc
      _ = (A i i).re*((w i)^2*‖g i‖^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hi (by positivity)
  have hEq : (∑ i, (w i)^2*phaseGibbsInteraction A ε g i)=
      2*(∑ i, (w i)^2*(conj (g i)*(A*ᵥg) i).re)-
        2*ε*(∑ i, (w i)^2*(A i i).re*‖g i‖^2) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ ↦ by unfold phaseGibbsInteraction; ring)
  rw [hEq]
  change 2*(c-θ*M-ε*M)*S≤_
  nlinarith only [hMain,mul_le_mul_of_nonneg_left hDiag (show 0≤2*ε by positivity)]

end NHBandPoisson
