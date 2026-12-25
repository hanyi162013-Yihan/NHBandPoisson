module

public import NHBandPoisson.GinibreShiftedTensorQuadraticDeterminant
public import NHBandPoisson.CrossoverRankOneRegularQuadraticTrace
public import NHBandPoisson.CrossoverRankOneQuadraticTraceMonomials

/-! Cyclic lag formulas for the trace-log coefficient of matrix-valued
local terms in the scalar bulk augmentation. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Fin.CommRing Kronecker Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
local notation "J" => Fin (l+1)
local notation "S" => J ⊕ J
local notation "M" => Matrix X X ℂ
local notation "G" => Matrix S S ℂ
local notation "B" => Matrix (S×X) (S×X) ℂ

/-- The two scalar inverse entries joining a pair of local blocks at lag (j). -/
def ginibreFlatQuadraticLagCoefficient (a : ℂ) (s t u v : Bool) (d e j : J) : ℂ :=
  let K := (ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹
  K (ginibreSiteEdgeLabel t d) (ginibreSiteEdgeLabel u j) *
    K (ginibreSiteEdgeLabel v (j+e)) (ginibreSiteEdgeLabel s 0)

private theorem norm_trace_le_card_mul_operatorNorm (A : M) : ‖A.trace‖≤(Fintype.card X:ℝ)*‖A‖ := by
  refine (norm_sum_le _ _).trans ?_
  calc
    (∑ i : X,‖A i i‖) ≤ ∑ _i : X,‖A‖ := Finset.sum_le_sum fun i _ ↦ by
      let v : EuclideanSpace ℂ X := PiLp.single 2 i 1
      have hv : ‖v‖=1 := by simp [v,PiLp.norm_single]
      have h := (PiLp.norm_apply_le ((EuclideanSpace.equiv X ℂ).symm (A *ᵥ ⇑v)) i).trans
        (A.l2_opNorm_mulVec v)
      rw [hv,mul_one] at h
      simpa [v,PiLp.ofLp_single,Matrix.mulVec_single_one] using h
    _ = _ := by simp [nsmul_eq_mul]

theorem norm_sum_trace_mul_cyclicLag_le_cauchy (L R : J→M) (j : J) :
    ‖∑ i : J,(L i*R (i+j)).trace‖≤
      (Fintype.card X:ℝ)*Real.sqrt (∑ i,‖L i‖^2)*Real.sqrt (∑ i,‖R i‖^2) := by
  calc
    _ ≤ ∑ i : J,‖(L i*R (i+j)).trace‖ := norm_sum_le _ _
    _ ≤ ∑ i : J,(Fintype.card X:ℝ)*(‖L i‖*‖R (i+j)‖) := Finset.sum_le_sum fun i _ ↦
      (norm_trace_le_card_mul_operatorNorm (L i*R (i+j))).trans
        (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Nat.cast_nonneg _))
    _ ≤ _ := by
      rw [← Finset.mul_sum,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset J) (fun i ↦ ‖L i‖) (fun i ↦ ‖R (i+j)‖)
      rw [show (∑ i : J,‖R (i+j)‖^2)=∑ i,‖R i‖^2 from Equiv.sum_comp (Equiv.addRight j)
        (fun i ↦ ‖R i‖^2)] at h
      exact h

theorem norm_sub_sum_trace_mul_cyclicLag_le (L L' R R' : J→M) (j : J) :
    ‖(∑ i : J,(L i*R (i+j)).trace)-(∑ i : J,(L' i*R' (i+j)).trace)‖≤
      (Fintype.card X:ℝ)*(Real.sqrt (∑ i,‖L i-L' i‖^2)*Real.sqrt (∑ i,‖R i‖^2)+
        Real.sqrt (∑ i,‖L' i‖^2)*Real.sqrt (∑ i,‖R i-R' i‖^2)) := by
  let A := ∑ i : J,((L i-L' i)*R (i+j)).trace
  let D := ∑ i : J,(L' i*(R (i+j)-R' (i+j))).trace
  have hEq : (∑ i : J,(L i*R (i+j)).trace)-(∑ i : J,(L' i*R' (i+j)).trace)=A+D := by
    simp only [A,D,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub]
    exact Finset.sum_congr rfl fun i _ ↦ by abel
  rw [hEq]
  refine (norm_add_le A D).trans ((add_le_add
    (norm_sum_trace_mul_cyclicLag_le_cauchy (fun i ↦ L i-L' i) R j)
    (norm_sum_trace_mul_cyclicLag_le_cauchy L' (fun i ↦ R i-R' i) j)).trans_eq ?_)
  ring

theorem norm_sum_trace_mul_cyclicLag_le (L R : J→M) (j : J) :
    ‖∑ i : J,(L i*R (i+j)).trace‖≤
      (Fintype.card X:ℝ)/2*((∑ i,‖L i‖^2)+(∑ i,‖R i‖^2)) := by
  calc
    _ ≤ ∑ i : J,‖(L i*R (i+j)).trace‖ := norm_sum_le _ _
    _ ≤ ∑ i : J,(Fintype.card X:ℝ)/2*(‖L i‖^2+‖R (i+j)‖^2) := by
      apply Finset.sum_le_sum
      intro i _
      refine (norm_trace_le_card_mul_operatorNorm _).trans
        ((mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Nat.cast_nonneg _)).trans ?_)
      have h : ‖L i‖*‖R (i+j)‖≤(‖L i‖^2+‖R (i+j)‖^2)/2 := by
        nlinarith only [sq_nonneg (‖L i‖-‖R (i+j)‖)]
      calc
        _ ≤ (Fintype.card X:ℝ)*((‖L i‖^2+‖R (i+j)‖^2)/2) :=
          mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
        _ = _ := by ring
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib]
      congr 2
      exact Equiv.sum_comp (Equiv.addRight j) (fun i ↦ ‖R i‖^2)

private theorem trace_mul_single_kronecker_mul_single_kronecker (K : G)
    (r s u v : S) (L R : M) :
    (((K ⊗ₖ (1:M))*(Matrix.single r s (1:ℂ) ⊗ₖ L))*
      ((K ⊗ₖ (1:M))*(Matrix.single u v (1:ℂ) ⊗ₖ R))).trace =
        (K s u*K v r)*(L*R).trace := by
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,
    Matrix.one_mul,← Matrix.mul_kronecker_mul,Matrix.trace_kronecker]
  congr 1
  rw [← Matrix.mul_assoc,Matrix.trace_mul_single,Matrix.mul_apply]
  have h (j : S) : (K*Matrix.single r s (1:ℂ)) v j =
      if j=s then K v r else 0 := by
    split_ifs with hj
    · rw [hj,Matrix.mul_single_apply_same,mul_one]
    · exact Matrix.mul_single_apply_of_ne 1 r s v j hj K
  simp only [h,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change (K v r*K s u)*1=_
  rw [mul_one,mul_comm]

set_option maxHeartbeats 4000000 in
theorem trace_mul_ginibreFlatShiftedBlockPerturbation_mul (a : ℂ)
    (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det)
    (s t u v : Bool) (d e : J) (L R : J→M) :
    let F := ginibreFlatAugmentedSiteEdge (l+1) a
    let C : B := F ⊗ₖ (1:M)
    ((C⁻¹*ginibreShiftedBlockPerturbation s t d L)*
      (C⁻¹*ginibreShiftedBlockPerturbation u v e R)).trace =
      ∑ j : J, ginibreFlatQuadraticLagCoefficient a s t u v d e j*
        ∑ i : J,(L i*R (i+j)).trace := by
  intro F C
  have hInv : C⁻¹=F⁻¹ ⊗ₖ (1:M) := (ginibreKronecker_one_det_inv F hA).2
  rw [hInv]
  let K := F⁻¹
  let A (i : J) := Matrix.single (ginibreSiteEdgeLabel s i) (ginibreSiteEdgeLabel t (i+d)) (1:ℂ) ⊗ₖ L i
  let D (i : J) := Matrix.single (ginibreSiteEdgeLabel u i) (ginibreSiteEdgeLabel v (i+e)) (1:ℂ) ⊗ₖ R i
  change (((K ⊗ₖ (1:M))*(∑ i,A i))*((K ⊗ₖ (1:M))*(∑ i,D i))).trace=_
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum]
  rw [Finset.sum_comm]
  let P (i j : J) := (((K ⊗ₖ (1:M))*A i)*((K ⊗ₖ (1:M))*D j)).trace
  change (∑ i,∑ j,P i j)=_
  have hTerm (i j : J) : P i (i+j)=
      ginibreFlatQuadraticLagCoefficient a s t u v d e j*(L i*R (i+j)).trace := by
    unfold P A D
    rw [trace_mul_single_kronecker_mul_single_kronecker]
    let shift := Equiv.sumCongr (Equiv.addRight i) (Equiv.addRight i)
    have hShift (b : Bool) (p : J) : shift (ginibreSiteEdgeLabel b p)=ginibreSiteEdgeLabel b (i+p) := by
      cases b <;> simp [shift,ginibreSiteEdgeLabel,add_comm]
    have hEntry (p q : S) : K (shift p) (shift q)=K p q :=
      congrArg (fun Q : G ↦ Q p q) (ginibreFlatAugmentedSiteEdge_inv_addRight a hA i)
    have h₁ := hEntry (ginibreSiteEdgeLabel t d) (ginibreSiteEdgeLabel u j)
    have h₂ := hEntry (ginibreSiteEdgeLabel v (j+e)) (ginibreSiteEdgeLabel s 0)
    simp only [hShift] at h₁
    simp only [hShift,add_zero] at h₂
    rw [h₁,show i+j+e=i+(j+e) from add_assoc _ _ _,h₂]
    rfl
  have hSum (i : J) : (∑ j,P i j)=
      ∑ j : J,ginibreFlatQuadraticLagCoefficient a s t u v d e j*(L i*R (i+j)).trace := by
    rw [← Equiv.sum_comp (Equiv.addLeft i)]
    exact Finset.sum_congr rfl fun j _ ↦ hTerm i j
  simp_rw [hSum]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

variable {F H A : Type*} [Fintype F] [DecidableEq F] [Fintype H] [DecidableEq H] [Fintype A]
local notation "Term" => GinibreShiftedTensorTerm l F H
local notation "P" => Matrix (F×H) (F×H) ℂ

theorem crossoverEdgeTraceLogCoefficient_shiftedTensorTerms (a : ℂ)
    (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det)
    (T : A→Term) (L : A→J→Matrix F F ℂ) (R : A→J→Matrix H H ℂ) :
    let K := (ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹
    let C := ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:P)
    crossoverEdgeTraceLogCoefficient C (∑ c,(T c).linear) (∑ c,(T c).quadratic (L c) (R c)) =
      (∑ c,K (ginibreSiteEdgeLabel (T c).colSite (T c).offset) (ginibreSiteEdgeLabel (T c).rowSite 0)*
        ∑ i,((T c).quadraticTensor (L c) (R c) i).trace) -
      (∑ c,∑ d,∑ j : J,ginibreFlatQuadraticLagCoefficient a
        (T c).rowSite (T c).colSite (T d).rowSite (T d).colSite (T c).offset (T d).offset j*
          ∑ i,((T c).linearTensor i*(T d).linearTensor (i+j)).trace)/2 := by
  intro K C
  unfold crossoverEdgeTraceLogCoefficient
  congr 1
  · rw [Matrix.mul_sum,Matrix.trace_sum]
    exact Finset.sum_congr rfl fun c _ ↦ trace_ginibreFlatShiftedBlockPerturbation a hA
      (T c).rowSite (T c).colSite (T c).offset ((T c).quadraticTensor (L c) (R c))
  · rw [pow_two]
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    exact trace_mul_ginibreFlatShiftedBlockPerturbation_mul a hA
      (T c).rowSite (T c).colSite (T d).rowSite (T d).colSite (T c).offset (T d).offset
      (T c).linearTensor (T d).linearTensor

theorem ginibreFlatQuadraticLagCoefficient_eq_rankOneTemplate
    {k : ℕ} (a : ℂ) (R R₁ V V₁ : J→Matrix (Fin k) (Fin k) ℂ)
    (actual linear : J→GinibreSpecialLinearBlocks (Matrix (Fin k) (Fin k) ℂ))
    (c d : Fin 9) (j : J) :
    let T := ginibreRingScalarDeterminantTerms a R R₁ V V₁ actual linear
    ginibreFlatQuadraticLagCoefficient a (T c).rowSite (T c).colSite (T d).rowSite (T d).colSite
      (T c).offset (T d).offset j = crossoverRankOneRegularTraceLagCoefficient l a c d j := by
  fin_cases c <;> fin_cases d <;> rfl

theorem crossoverEdgeTraceLogCoefficient_ginibreRingScalarDeterminantTerms
    {k : ℕ} (a : ℂ) (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det)
    (R R₁ V V₁ : J→Matrix (Fin k) (Fin k) ℂ)
    (actual linear : J→GinibreSpecialLinearBlocks (Matrix (Fin k) (Fin k) ℂ))
    (L D : Fin 9→J→Matrix (Fin k) (Fin k) ℂ) :
    let T := ginibreRingScalarDeterminantTerms a R R₁ V V₁ actual linear
    let C := ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:Matrix (Fin k×Fin k) (Fin k×Fin k) ℂ)
    crossoverEdgeTraceLogCoefficient C (∑ c,(T c).linear) (∑ c,(T c).quadratic (L c) (D c)) =
      (∑ c,crossoverRankOneRegularSingleTraceCoefficient l a c*
        ∑ i,((T c).quadraticTensor (L c) (D c) i).trace) -
      (∑ c,∑ d,∑ j : J,crossoverRankOneRegularTraceLagCoefficient l a c d j*
          ∑ i,((T c).linearTensor i*(T d).linearTensor (i+j)).trace)/2 := by
  intro T C
  rw [crossoverEdgeTraceLogCoefficient_shiftedTensorTerms a hA T L D]
  have hPair (c d : Fin 9) (j : J) :
      ginibreFlatQuadraticLagCoefficient a (T c).rowSite (T c).colSite (T d).rowSite (T d).colSite
        (T c).offset (T d).offset j = crossoverRankOneRegularTraceLagCoefficient l a c d j :=
    ginibreFlatQuadraticLagCoefficient_eq_rankOneTemplate a R R₁ V V₁ actual linear c d j
  have hSingle (c : Fin 9) :
      (ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹ (ginibreSiteEdgeLabel (T c).colSite (T c).offset)
        (ginibreSiteEdgeLabel (T c).rowSite 0) = crossoverRankOneRegularSingleTraceCoefficient l a c := by
    fin_cases c <;> rfl
  simp only [hPair,hSingle]

end NHBandPoisson
