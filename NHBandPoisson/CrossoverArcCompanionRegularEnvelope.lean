module

public import NHBandPoisson.CrossoverArcCompanionDefectGrades
public import NHBandPoisson.CrossoverRankOneClippedInverseSums
public import NHBandPoisson.CrossoverArcPhysicalCompanionReadout

/-! Normalizing by the current regular base determinant removes its extensive
factor. The remaining interval oscillations can be averaged grade by grade. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

def crossoverArcCompanionGradeEnvelope {l : ℕ} (d : ℕ) (κ : ℝ) (x : Fin l → ℝ) : ℝ :=
  ∑ p∈Finset.range (d+1), (κ^p/(p.factorial:ℝ))*
    Real.exp (3*ginibreScalarDiagonalIntervalSupport 1 x+ginibreScalarDiagonalIntervalSupport p x)

theorem exists_norm_crossoverArcCenteredCompanionReadout_le_gradeEnvelope :
    ∃ η A K : ℝ, 0<η ∧ 0<A ∧ 0<K ∧ ∀ l : ℕ, 3≤l+1 →
      ∀ (x : Fin l → ℝ) (y : Fin (l+1) → ℝ) (a g R : Fin (l+1) → ℂ) (w : ℂ) {B : ℝ},
      let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ i,x i)
      let L := ((l+1:ℕ):ℝ)
      (∀ i,|b i|≤η ∧ |y i|≤η ∧ ‖R i-1‖≤η) → (∀ i, ‖g i‖≤1) → (∀ i, ‖a i‖≤B) →
      ‖crossoverArcCenteredCompanionReadout b y a g w R‖ ≤
        A*crossoverArcCompanionGradeEnvelope (2*(l+1)+2) (K*L*(‖w‖+4*B)) x := by
  obtain ⟨η,C,hη,hC,hInv⟩ := exists_crossoverRankOneClippedSiteEdge_inverse_sums (δ:=1) zero_lt_one
  obtain ⟨A,hA,hGrade⟩ := exists_norm_coeff_crossoverArcCenteredCompanionFlatSourcePolynomial_le hC hC.le
  refine ⟨η,A,4*C,hη,hA,by positivity,?_⟩
  intro l hl x y a g R w B b L hLocal hg ha
  let D := crossoverRankOneRegularSiteEdge b y R 0
  let s (i : Fin (l+1)) := w*g i
  let P := crossoverArcCenteredCompanionFlatSourcePolynomial x y g a s D.det D
  let κ := 4*C*L*(‖w‖+4*B)
  let d := 2*(l+1)+2
  obtain ⟨hd,hi,hr,hc⟩ := hInv l hl 0 (by norm_num) b y R (by simpa using hLocal)
  have hs (i : Fin (l+1)) : ‖s i‖≤‖w‖ := by
    unfold s; rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hg i)
  have hRatio : ‖D.det/D.det‖≤Real.exp 0 := by rw [div_self (show D.det≠0 from hd.ne_zero),norm_one,Real.exp_zero]
  have hCoeff (p : ℕ) : ‖P.coeff p‖≤A*((κ^p/(p.factorial:ℝ))*
      Real.exp (3*ginibreScalarDiagonalIntervalSupport 1 x+ginibreScalarDiagonalIntervalSupport p x)) := by
    have h := hGrade l p hl x y g a s D.det D hg ha hs hd hi hr hc 0 hRatio
    simpa only [zero_add,mul_left_comm,mul_comm,mul_assoc,P,κ,L] using h
  have hD : P.natDegree≤d := natDegree_crossoverArcCenteredCompanionFlatSourcePolynomial_le _ _ _ _ _ _ _
  have hR : crossoverArcCenteredCompanionReadout b y a g w R=P.eval 1/(3/2:ℂ) := by
    rw [eval_one_crossoverArcCenteredCompanionFlatSourcePolynomial]
    unfold crossoverArcCenteredCompanionReadout crossoverArcCenteredCompanionMatrix
    dsimp only
    ring
  rw [hR,norm_div]
  refine (div_le_self (norm_nonneg _) (by norm_num [norm_div])).trans ?_
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hD)]
  simp only [one_pow,mul_one]
  refine (norm_sum_le _ _).trans ?_
  unfold crossoverArcCompanionGradeEnvelope
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ ↦ hCoeff p

end NHBandPoisson
