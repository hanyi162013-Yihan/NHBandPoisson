module

public import NHBandPoisson.SchurFlagRingSpecialBound
public import NHBandPoisson.GinibreLocalAngularAlgebra
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! The actual residual of the ring special block preserves the
amplitude frame. Its support and energy are controlled by the local
regression and the microscopic source. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "I" => J × F
local notation "N" => I × F
local notation "M" => Matrix F F ℂ
local notation "V" => Matrix I F ℂ

def ginibreRingResidualBlock (Q : V) (T D : M) (ε : ℝ) : Matrix N N ℂ :=
  (1 : Matrix I I ℂ) ⊗ₖ ((ε:ℂ) • D) -
    ginibreAmbientFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q T ⊗ₖ (1:M)

theorem ginibreRingResidualBlock_mul_frame (Q : V) (T D : M) (ε : ℝ)
    (hC : ∀ i : J, (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q).PosDef) :
    ginibreRingResidualBlock Q T D ε * (Q ⊗ₖ (1:M)) =
      (Q ⊗ₖ (1:M)) * ((1:M) ⊗ₖ ((ε:ℂ) • D)-T ⊗ₖ (1:M)) := by
  unfold ginibreRingResidualBlock
  rw [Matrix.sub_mul,Matrix.mul_sub,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,ginibreRingAmbientFlagMean_mul_frame Q T hC]
  simp only [Matrix.one_mul,Matrix.mul_one]

private theorem ginibreRingAmbientFlagMean_apply_eq_zero (Q : V) (T : M) (a b : I)
    (h : ¬Adjacent a.1 b.1) :
    ginibreAmbientFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q T a b = 0 := by
  unfold ginibreAmbientFlagMean
  rw [Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  let C := flagConstraintCovariance (ginibreRingAmplitudeActive i) Q
  have hEq : ginibreRingAmplitudeBlock (k:=k) i*(Q*T)*(C⁻¹*Qᴴ*ginibreRingAmplitudeActive i) =
      (ginibreRingAmplitudeBlock (k:=k) i*(Q*T*C⁻¹*Qᴴ))*ginibreRingAmplitudeActive (k:=k) i := by
    simp only [Matrix.mul_assoc]
  change ((ginibreRingAmplitudeBlock (k:=k) i*(Q*T)*(C⁻¹*Qᴴ*ginibreRingAmplitudeActive (k:=k) i)) :
    Matrix I I ℂ) a b=0
  rw [hEq,ginibreRingAmplitudeBlock,ginibreRingAmplitudeActive,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hi : a.1=i
  · subst i
    simp [ginibreRingOrdinaryWeight,h]
  · simp [hi]

theorem ginibreRingResidualBlock_apply_eq_zero (Q : V) (T D : M) (ε : ℝ) (a b : N)
    (h : ¬Adjacent a.1.1 b.1.1) :
    ginibreRingResidualBlock Q T D ε a b=0 := by
  have hab : a.1 ≠ b.1 := by
    intro he
    apply h
    rw [congrArg Prod.fst he]
    exact Or.inl rfl
  change ((1 : Matrix I I ℂ) a.1 b.1)*(((ε:ℂ) • D) a.2 b.2) -
    (ginibreAmbientFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q T a.1 b.1)*
      ((1 : M) a.2 b.2)=0
  rw [Matrix.one_apply_ne hab,ginibreRingAmbientFlagMean_apply_eq_zero Q T _ _ h,
    zero_mul,zero_mul,sub_zero]

private theorem trace_re_kronecker_energy {A B : Type*} [Fintype A] [Fintype B]
    (X : Matrix A A ℂ) (Y : Matrix B B ℂ) :
    ((X ⊗ₖ Y)ᴴ*(X ⊗ₖ Y)).trace.re =
      (Xᴴ*X).trace.re*(Yᴴ*Y).trace.re := by
  have hX := (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg).2
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,Matrix.trace_kronecker,
    Complex.mul_re,← hX,zero_mul,sub_zero]

private theorem trace_re_sub_energy_le {A : Type*} [Fintype A] (X Y : Matrix A A ℂ) :
    ((X-Y)ᴴ*(X-Y)).trace.re ≤ 2*((Xᴴ*X).trace.re+(Yᴴ*Y).trace.re) := by
  simp only [trace_re_conjTranspose_mul_eq_sum_directionLengthSq,directionLengthSq,Matrix.sub_apply,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (X i j) (Y i j)) 2
  exact h.trans (by nlinarith only [sq_nonneg (‖X i j‖-‖Y i j‖)])

theorem trace_re_ginibreRingResidualBlock_energy_le (Q : V) (T D : M) (ε : ℝ)
    (hC : ∀ i : J, (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q).PosDef) :
    let R := ginibreRingResidualBlock Q T D ε
    let X := ginibreFlagMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q T
    (Rᴴ*R).trace.re ≤ 2*((l+1:ℕ)*(k:ℝ)*ε^2*ginibreHilbertSchmidtSq D+((k:ℝ)/3)*X) := by
  intro R X
  let G := ginibreAmbientFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q T
  have hI {A : Type} [Fintype A] [DecidableEq A] :
      (((1 : Matrix A A ℂ)ᴴ)*(1 : Matrix A A ℂ)).trace.re=(Fintype.card A:ℝ) := by simp
  have hD :
      ((((ε:ℂ) • D)ᴴ)*((ε:ℂ) • D)).trace.re = ε^2*ginibreHilbertSchmidtSq D := by
    change ginibreHilbertSchmidtSq ((ε:ℂ) • D)=_
    rw [ginibreHilbertSchmidtSq_smul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hG : (Gᴴ*G).trace.re=(1/3)*X :=
    trace_re_ginibreRingAmbientFlagMean_adjoint_mul Q T hC
  unfold R ginibreRingResidualBlock
  refine (trace_re_sub_energy_le _ _).trans_eq ?_
  rw [trace_re_kronecker_energy,trace_re_kronecker_energy,hI (A:=I),hI (A:=F),hD]
  change 2*((Fintype.card I:ℝ)*(ε^2*ginibreHilbertSchmidtSq D)+
    (Gᴴ*G).trace.re*(Fintype.card F:ℝ))=_
  simp only [hG,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  ring

theorem card_ginibreRingResidualBlock_row_support_le (hL : 3 ≤ l+1)
    (Q : V) (T D : M) (ε : ℝ) (a : N) :
    ((Finset.univ : Finset N).filter (fun b ↦ ginibreRingResidualBlock Q T D ε a b ≠ 0)).card ≤
      3*k*k := by
  classical
  let s := (Finset.univ : Finset N).filter (fun b ↦ ginibreRingResidualBlock Q T D ε a b ≠ 0)
  let t := (Finset.univ : Finset N).filter (fun b ↦ Adjacent a.1.1 b.1.1)
  have hSub : s ⊆ t := by
    intro b hb
    have hNZ := (Finset.mem_filter.mp hb).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    by_contra hAdj
    exact hNZ (ginibreRingResidualBlock_apply_eq_zero Q T D ε a b hAdj)
  refine (Finset.card_le_card hSub).trans_eq ?_
  unfold t
  have hc := Finset.sum_boole (R:=ℕ) (fun b : N ↦ Adjacent a.1.1 b.1.1) Finset.univ
  simp only [Nat.cast_id] at hc
  rw [← hc]
  have hCount (j : J) : (∑ _i : F, ∑ _d : F, if Adjacent a.1.1 j then (1:ℕ) else 0) =
      if Adjacent a.1.1 j then k*k else 0 := by
    by_cases hj : Adjacent a.1.1 j <;> simp [hj]
  simp_rw [Fintype.sum_prod_type,hCount]
  rw [sum_if_adjacent_eq_neighbors hL a.1.1 (fun _ ↦ k*k)]
  simp only [Fin.sum_univ_three]
  ring


theorem sum_ginibreRingResidualBlock_sq_rowNorms_le (Q : V) (T D : M) (ε : ℝ)
    (hC : ∀ i : J, (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q).PosDef) :
    let R := ginibreRingResidualBlock Q T D ε
    let X := ginibreFlagMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q T
    (∑ a : N, (Real.sqrt (∑ b : N, ‖R a b‖^2))^2) ≤
      2*((l+1:ℕ)*(k:ℝ)*ε^2*ginibreHilbertSchmidtSq D+((k:ℝ)/3)*X) := by
  intro R X
  have h (a : N) : (Real.sqrt (∑ b : N, ‖R a b‖^2))^2 = ∑ b : N, ‖R a b‖^2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  simp_rw [h]
  have hE := trace_re_ginibreRingResidualBlock_energy_le Q T D ε hC
  change (Rᴴ*R).trace.re ≤ _ at hE
  simpa only [trace_re_conjTranspose_mul_eq_sum_directionLengthSq,directionLengthSq] using hE

end NHBandPoisson
