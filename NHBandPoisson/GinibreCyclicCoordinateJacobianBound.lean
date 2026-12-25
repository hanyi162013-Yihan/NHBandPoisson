module

public import NHBandPoisson.GinibreCyclicJacobianExpansion
public import NHBandPoisson.GinibreCyclicJacobianBound
public import NHBandPoisson.GinibreAngularLocalJacobianBounds
public import NHBandPoisson.GinibreIncrementLinearError

/-! The Jacobian of the actual cyclic change of increments in Lebesgue coordinates. -/

@[expose] public noncomputable section

open Matrix Set
open scoped BigOperators Kronecker Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin k × Fin k
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem exists_ginibreCyclicCoordinateJacobian_formula (hk : 0<k) {qMax : ℝ}
    (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1) :
    ∃ C δ : ℝ, 0<C ∧ 0<δ ∧ ∀ l : ℕ, ∀ q ∈ Icc (0:ℝ) qMax, ∀ x : Fin (l+1) × I → ℝ,
      (∀ i, ‖ginibreCyclicCoordinateMatrix x i‖≤δ) →
      let ξ := ginibreCyclicCoordinateMatrix x
      let prev := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      ∃ ε : ℝ, |ε| ≤ C*∑ i, ginibreHilbertSchmidtSq (ξ i) ∧
        |(ginibreCyclicCoordinateJacobianMatrix prev β₀ β₁ x).det| =
          (β₁^(l+1)-(-β₀)^(l+1))^(k*k)*Real.exp ε := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨B,hB,hWeight⟩ := exists_ginibreAngularIncrementWeight_abs_bound hqMax₀ hqMax₁
  obtain ⟨b,d,hb,hd,hLoc⟩ := exists_ginibreAngularLocalJacobianBlocks_bound (k:=k) hk hB
  obtain ⟨e,he,hDiff⟩ := exists_ginibreHermitianLogProduct_differentiableAt_real (k:=k)
  obtain ⟨η,⟨hη₀,hη₁⟩,hRatio⟩ := exists_ginibreAngularIncrementWeight_uniform_ratio hqMax₀ hqMax₁
  let c := 2/(1-η)
  let D : ℝ := Fintype.card I
  let T := c*(4*D*b)
  let s := min d (min (e/(2*B)) (min 1 ((1/2)/T)))
  let C₀ := 2*c*D*b+32*c^2*D^2*b^2
  have hc : 0<c := div_pos (by norm_num) (sub_pos.mpr hη₁)
  have hB₀ : 0<B := by linarith
  have hD : 0<D := Nat.cast_pos.mpr Fintype.card_pos
  have hT : 0<T := by dsimp only [T]; positivity
  have hs : 0<s := by dsimp only [s]; positivity
  have hC₀ : 0<C₀ := by dsimp only [C₀]; positivity
  have hk' : 0<(k:ℝ) := Nat.cast_pos.mpr hk
  refine ⟨4*C₀*(k:ℝ)^2,s/2,by positivity,by positivity,fun l q hq x hx ↦ ?_⟩
  let prev := (finRotate (l+1)).symm
  let ξ := ginibreCyclicCoordinateMatrix x
  let β₀ := ginibreAngularIncrementWeight q
  let β₁ := 1-β₀
  let A := ginibreCyclicFilterMatrix (l+1) β₀ β₁
  let D₀ (i : Fin (l+1)) := ginibreAngularLocalRightCommutator β₀ β₁ (ξ (prev i))
  let D₁ (i : Fin (l+1)) := ginibreAngularLocalLeftCommutator β₀ β₁ (ξ i)
  let R₀ (i : Fin (l+1)) := ginibreAngularLocalRightRemainder β₀ β₁ (ξ (prev i)) (ξ i)
  let R₁ (i : Fin (l+1)) := ginibreAngularLocalLeftRemainder β₀ β₁ (ξ (prev i)) (ξ i)
  let w (i : Fin (l+1)) := ‖ξ (prev i)‖+‖ξ i‖
  have hw (i : Fin (l+1)) : 0≤w i ∧ w i≤s := by
    change 0≤‖ξ (prev i)‖+‖ξ i‖ ∧ ‖ξ (prev i)‖+‖ξ i‖≤s
    exact ⟨by positivity,by linarith only [hx (prev i),hx i]⟩
  obtain ⟨hβ₀,hβ₁⟩ := hWeight q hq
  have hβ : 1/2≤β₁ := (ginibreAngularIncrementWeight_contracts q hq.1 (hq.2.trans_lt hqMax₁)).1
  have hβpos : 0<β₁ := by linarith
  have hρ : |(-β₀)/β₁|≤η := hRatio q hq
  have hUnitA : IsUnit A.det := isUnit_det_ginibreCyclicFilterMatrix l β₀ β₁ hβpos (hρ.trans_lt hη₁)
  have hUnit : IsUnit (A ⊗ₖ (1:Matrix I I ℝ)).det := by
    rw [Matrix.det_kronecker,Matrix.det_one,one_pow,mul_one]
    exact hUnitA.pow _
  have hinv := l2_norm_inv_ginibreCyclicFilterMatrix_real_coordinates_le l k hk β₀ β₁ hη₁ hβ hρ
  have hSmall : c*(4*D*b*s)≤1/2 := by
    have h := (min_le_right d _).trans ((min_le_right (e/(2*B)) _).trans (min_le_right 1 ((1/2)/T)))
    have h' := (le_div_iff₀ hT).mp h
    change s*T≤(1/2:ℝ) at h'
    calc
      _ = s*T := by unfold T; ring
      _ ≤ _ := h'
  have hLocal (i : Fin (l+1)) (a j : I) :=
    hLoc β₀ β₁ hβ₀ hβ₁ (ξ (prev i)) (ξ i) ((hw i).2.trans (min_le_left _ _)) a j
  obtain ⟨ε,hε,hDet⟩ := exists_ginibreCyclicJacobian_logCorrection_le A prev D₀ D₁ R₀ R₁ w
    hb.le hc.le hs.le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    hw hUnit hinv hSmall
    (fun i ↦ ⟨(trace_ginibreAngularLocalCommutators_eq_zero β₀ β₁ (ξ (prev i)) (ξ i)).2,
      (trace_ginibreAngularLocalCommutators_eq_zero β₀ β₁ (ξ (prev i)) (ξ i)).1⟩)
    (fun i a j ↦ ⟨(hLocal i a j).2.1,(hLocal i a j).1⟩)
    (fun i a j ↦ ⟨(hLocal i a j).2.2.2,(hLocal i a j).2.2.1⟩)
  have hDeriv (i : Fin (l+1)) :
      DifferentiableAt ℝ (fun p : M × M ↦ ginibreHermitianLogProduct p.1 p.2)
        (β₀ • ξ (prev i),β₁ • ξ i) := by
    apply hDiff
    rw [Prod.norm_def,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    have hW : B*w i<e := by
      have h := (hw i).2.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hTwo : w i*(2*B)≤e := (le_div_iff₀ (by positivity : 0<2*B)).mp h
      nlinarith only [hTwo,he]
    exact max_lt ((mul_le_mul hβ₀ (le_add_of_nonneg_right (norm_nonneg _))
      (norm_nonneg _) hB₀.le).trans_lt hW)
      ((mul_le_mul hβ₁ (le_add_of_nonneg_left (norm_nonneg _))
        (norm_nonneg _) hB₀.le).trans_lt hW)
  have hWsum : (∑ i, (w i)^2)≤4*∑ i, ‖ξ i‖^2 := by
    have hSq (i : Fin (l+1)) : (w i)^2 ≤ 2*(‖ξ (prev i)‖^2+‖ξ i‖^2) := by
      unfold w
      nlinarith only [sq_nonneg (‖ξ (prev i)‖-‖ξ i‖)]
    refine (Finset.sum_le_sum fun i _ ↦ hSq i).trans_eq ?_
    rw [← Finset.mul_sum,Finset.sum_add_distrib,prev.sum_comp (fun i ↦ ‖ξ i‖^2)]
    ring
  have hHsum : (∑ i, ‖ξ i‖^2)≤(k:ℝ)^2*∑ i, ginibreHilbertSchmidtSq (ξ i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := pow_le_pow_left₀ (show 0≤ginibreMatrixOperatorNorm (ξ i) from norm_nonneg _)
      (ginibreMatrixOperatorNorm_le_hilbertSchmidt (ξ i)) 2
    rwa [mul_pow,Real.sq_sqrt (ginibreHilbertSchmidtSq_nonneg' _)] at h
  refine ⟨ε,(hε.trans (mul_le_mul_of_nonneg_left hWsum hC₀.le)).trans ?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHsum (by norm_num)) hC₀.le).trans_eq
      (by ring)
  · rw [ginibreCyclicCoordinateJacobianMatrix_eq_expansion l β₀ β₁ x hDeriv]
    change |((A ⊗ₖ (1:Matrix I I ℝ))+
      (ginibreCyclicJacobianBlock (Equiv.refl _) D₀+ginibreCyclicJacobianBlock prev D₁)+
      (ginibreCyclicJacobianBlock (Equiv.refl _) R₀+ginibreCyclicJacobianBlock prev R₁)).det| = _
    rw [hDet,det_ginibreCyclicFilterMatrix_real_coordinates]
    have hPos : 0<β₁^(l+1)-(-β₀)^(l+1) := by
      apply sub_pos.mpr ((le_abs_self _).trans_lt ?_)
      rw [abs_pow]
      have h' := hρ.trans_lt hη₁
      rw [abs_div,abs_of_pos hβpos,div_lt_one hβpos] at h'
      exact pow_lt_pow_left₀ h' (abs_nonneg _) (Nat.succ_ne_zero l)
    rw [abs_of_nonneg (pow_nonneg hPos.le _)]

end NHBandPoisson
