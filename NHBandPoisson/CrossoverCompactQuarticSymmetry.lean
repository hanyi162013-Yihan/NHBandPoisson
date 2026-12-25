module

public import NHBandPoisson.GinibreAngularBCHTrace
public import NHBandPoisson.GinibreAngularMixedCubic

/-! The first variation of the compact mixed cubic is odd under
transpose when the variation is a commutator correction. -/

@[expose] public noncomputable section

open Matrix MeasureTheory

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def crossoverAngularMixedCubicVariation (X Y A B : M) : ℂ :=
  (A*Y^2).trace+(B*(Y*X+X*Y)).trace-(A*(Y*X+X*Y)).trace-(B*X^2).trace

theorem trace_crossoverAngularMixedCubic_linearTerm (X Y A B : M) :
    (A*Y^2+X*(B*Y+Y*B)-(A*X+X*A)*Y-X^2*B).trace=
      crossoverAngularMixedCubicVariation X Y A B := by
  have h₁ : (X*(B*Y)).trace=(B*(Y*X)).trace := by
    rw [← Matrix.mul_assoc B Y X]
    exact Matrix.trace_mul_comm X (B*Y)
  have h₂ : (X*(Y*B)).trace=(B*(X*Y)).trace := Matrix.trace_mul_cycle' X Y B
  have h₃ : (X*A*Y).trace=(A*(Y*X)).trace := by
    rw [Matrix.mul_assoc X A Y,← Matrix.mul_assoc A Y X]
    exact Matrix.trace_mul_comm X (A*Y)
  unfold crossoverAngularMixedCubicVariation
  rw [Matrix.mul_add,Matrix.add_mul]
  simp only [Matrix.trace_sub,Matrix.trace_add,Matrix.mul_add,h₁,h₂,h₃,
    Matrix.mul_assoc A X Y,Matrix.trace_mul_comm (X^2) B]
  ring

theorem trace_crossoverAngularScaledBCHCommutator_cross (s b : ℂ) (X Y : M) :
    ((s • X+b • Y)*ginibreAngularBCHCommutator X Y).trace=0 := by
  rw [ginibreAngularBCHCommutator,Matrix.mul_smul,Matrix.trace_smul,Matrix.add_mul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,
    Matrix.mul_sub,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_sub,
    Matrix.trace_mul_cycle' X Y X,Matrix.trace_mul_cycle' Y X Y]
  simp only [sub_self,smul_zero,add_zero]

theorem transpose_ginibreAngularBCHCommutator (X Y : M) :
    ginibreAngularBCHCommutator Xᵀ Yᵀ=-(ginibreAngularBCHCommutator X Y)ᵀ := by
  unfold ginibreAngularBCHCommutator
  rw [Matrix.transpose_smul,Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_mul,← smul_neg,neg_sub]

theorem crossoverAngularMixedCubicVariation_transpose (X Y A B : M) :
    crossoverAngularMixedCubicVariation Xᵀ Yᵀ (-Aᵀ) (-Bᵀ) =
      -crossoverAngularMixedCubicVariation X Y A B := by
  have hSq (X : M) : (Xᵀ)^2=(X^2)ᵀ := (Matrix.transpose_pow X 2).symm
  have hAnti : Yᵀ*Xᵀ+Xᵀ*Yᵀ=(Y*X+X*Y)ᵀ := by
    rw [Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_mul,add_comm]
  have hTrace (P Q : M) : ((-Pᵀ)*Qᵀ).trace=-(P*Q).trace := by
    rw [Matrix.neg_mul,Matrix.trace_neg,← Matrix.transpose_mul,Matrix.trace_transpose,Matrix.trace_mul_comm]
  unfold crossoverAngularMixedCubicVariation
  rw [hSq,hSq,hAnti,hTrace,hTrace,hTrace,hTrace]
  ring

theorem integral_crossoverAngularMixedCubicVariation_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (T : Ω→Ω) (hT : MeasurePreserving T μ μ)
    (X Y A B : Ω→M)
    (hX : ∀ u,X (T u)=(X u)ᵀ) (hY : ∀ u,Y (T u)=(Y u)ᵀ)
    (hA : ∀ u,A (T u)=-(A u)ᵀ) (hB : ∀ u,B (T u)=-(B u)ᵀ)
    (hF : AEStronglyMeasurable (fun u ↦ crossoverAngularMixedCubicVariation (X u) (Y u) (A u) (B u)) μ) :
    (∫ u,crossoverAngularMixedCubicVariation (X u) (Y u) (A u) (B u) ∂μ)=0 := by
  let F (u : Ω) := crossoverAngularMixedCubicVariation (X u) (Y u) (A u) (B u)
  have hOdd (u : Ω) : F (T u)=-F u := by
    unfold F
    rw [hX,hY,hA,hB,crossoverAngularMixedCubicVariation_transpose]
  have hEq : (∫ u,F (T u) ∂μ)=(∫ u,F u ∂μ) := by
    have hm : AEStronglyMeasurable F (μ.map T) := hT.map_eq.symm ▸ hF
    rw [← integral_map hT.measurable.aemeasurable hm,hT.map_eq]
  simp_rw [hOdd,integral_neg] at hEq
  change (∫ u,F u ∂μ)=0
  linear_combination (-1/2:ℂ)*hEq

end NHBandPoisson
