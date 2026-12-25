module

public import NHBandPoisson.CrossoverConeHeatPointwiseSemigroup

/-! The analytic heat transition density is invariant under invertible
congruence and satisfies Chapman–Kolmogorov at every positive start and end. -/

public noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory Unitary
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise ProbabilityTheory

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "U[" k "]" => ComplexUnitary (Fin k)
local notation "V[" k "]" => Fin k → ℝ

def crossoverConePositiveCongruence {k : ℕ} (A : M[k]) (hA : IsUnit A) (P : P[k]) : P[k] :=
  ⟨crossoverConeFactorCongruence A P.val,hA.posDef_star_right_conjugate_iff.mpr P.property⟩

private theorem measurable_crossoverConePositiveCongruence {k : ℕ} (A : M[k]) (hA : IsUnit A) :
    Measurable (crossoverConePositiveCongruence A hA) := by
  apply Measurable.subtype_mk
  change Measurable (fun P : P[k] ↦ crossoverConeFactorCongruence A P.val)
  exact (measurable_crossoverConeFactorCongruence A).comp measurable_subtype_coe

private theorem crossoverConeIdentityHeatDensity_unitary (k : ℕ) (T : ℝ) (Q : M[k+1]) (u : U[k+1]) :
    crossoverConeIdentityHeatDensity k T (crossoverConeFactorCongruence u.val Q) =
      crossoverConeIdentityHeatDensity k T Q := by
  have hC : (crossoverConeFactorCongruence u.val Q).charpoly = Q.charpoly := by
    change ((u.val*Q)*u.valᴴ).charpoly = Q.charpoly
    rw [Matrix.charpoly_mul_comm,← Matrix.mul_assoc,← Matrix.star_eq_conjTranspose,
      Unitary.coe_star_mul_self,Matrix.one_mul]
  unfold crossoverConeIdentityHeatDensity crossoverConeSortedLogSpectrum
  rw [hC]

private theorem isUnit_choleskyFactor (k : ℕ) (P : P[k+1]) :
    IsUnit (crossoverPositiveConeCholeskyFactor k P) :=
  isUnit_of_mul_isUnit_left ((crossoverPositiveConeCholeskyFactor_gram k P).symm ▸ P.property.isUnit)

set_option maxHeartbeats 1600000 in
theorem crossoverConeHeatTransitionDensity_congruence (k : ℕ) (T : ℝ) (A : M[k+1])
    (hA : IsUnit A) (P : P[k+1]) (Q : M[k+1]) :
    crossoverConeHeatTransitionDensity k T (crossoverConePositiveCongruence A hA P)
      (crossoverConeFactorCongruence A Q) = crossoverConeHeatTransitionDensity k T P Q := by
  let P' := crossoverConePositiveCongruence A hA P
  let B := crossoverPositiveConeCholeskyFactor k P
  let C := crossoverPositiveConeCholeskyFactor k P'
  have hC : C*Cᴴ = (A*B)*(A*B)ᴴ := by
    rw [crossoverPositiveConeCholeskyFactor_gram k P']
    change (A*P.val)*Aᴴ = (A*B)*(A*B)ᴴ
    rw [← crossoverPositiveConeCholeskyFactor_gram k P,Matrix.conjTranspose_mul]
    simp only [B,Matrix.mul_assoc]
  have hBu := isUnit_choleskyFactor k P
  have hCu := isUnit_choleskyFactor k P'
  have hBt : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp hBu
  have hCt : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det _).mp hCu
  obtain ⟨u,hu⟩ := exists_crossoverRightUnitary_of_gram_eq hCu hC
  have hL : C⁻¹*(A*B) = u.val := by
    rw [← hu,Matrix.nonsing_inv_mul_cancel_left C u.val hCt]
  have hAB : C⁻¹*A = u.val*B⁻¹ := by
    calc
      _ = ((C⁻¹*A)*B)*B⁻¹ := (Matrix.mul_nonsing_inv_cancel_right B (C⁻¹*A) hBt).symm
      _ = _ := by rw [Matrix.mul_assoc C⁻¹ A B,hL]
  have hComp : (crossoverConeFactorCongruence C⁻¹ : M[k+1] → M[k+1]) ∘
      crossoverConeFactorCongruence A =
      (crossoverConeFactorCongruence u.val : M[k+1] → M[k+1]) ∘ crossoverConeFactorCongruence B⁻¹ := by
    rw [crossoverConeFactorCongruence_comp,crossoverConeFactorCongruence_comp,hAB]
  change crossoverConeIdentityHeatDensity k T (crossoverConeFactorCongruence C⁻¹ (crossoverConeFactorCongruence A Q)) =
    crossoverConeIdentityHeatDensity k T (crossoverConeFactorCongruence B⁻¹ Q)
  exact (congrArg (crossoverConeIdentityHeatDensity k T) (congrFun hComp Q)).trans
    (crossoverConeIdentityHeatDensity_unitary k T (crossoverConeFactorCongruence B⁻¹ Q) u)

theorem crossoverConeHeatTransitionDensity_identity (k : ℕ) (T : ℝ) (Q : M[k+1]) :
    crossoverConeHeatTransitionDensity k T (crossoverConeDiagonalState (0:V[k+1])) Q =
      crossoverConeIdentityHeatDensity k T Q := by
  unfold crossoverConeHeatTransitionDensity
  rw [crossoverPositiveConeCholeskyFactor_diagonalState]
  simp only [Pi.zero_apply,zero_div,Real.exp_zero,Complex.ofReal_one,Matrix.diagonal_one,inv_one]
  change crossoverConeIdentityHeatDensity k T (((1:M[k+1])*Q)*(1:M[k+1])ᴴ) = _
  simp

private theorem map_crossoverConePositiveCongruence_crossoverFreeWeylConeKernel_identity
    {T : ℝ} (hT : 0<T) (k : ℕ) (P : P[k+1]) :
    let A := crossoverPositiveConeCholeskyFactor k P
    let hA : IsUnit A := isUnit_choleskyFactor k P
    (crossoverFreeWeylConeKernel T k (crossoverConeDiagonalState (0:V[k+1]))).map
      (crossoverConePositiveCongruence A hA) = crossoverFreeWeylConeKernel T k P := by
  intro A hA
  let I := crossoverConeDiagonalState (0:V[k+1])
  let F := crossoverConePositiveCongruence A hA
  let G : M[k+1] → M[k+1] := crossoverConeFactorCongruence A
  have hF : Measurable F := measurable_crossoverConePositiveCongruence A hA
  have hG : Measurable G := measurable_crossoverConeFactorCongruence A
  have hEmb : MeasurableEmbedding (Subtype.val : P[k+1] → M[k+1]) :=
    MeasurableEmbedding.subtype_coe (measurableSet_crossoverPositiveCone (k+1))
  change (crossoverFreeWeylConeKernel T k I).map F = crossoverFreeWeylConeKernel T k P
  apply hEmb.map_injective
  rw [Measure.map_map measurable_subtype_coe hF]
  change (crossoverFreeWeylConeKernel T k I).map (G ∘ Subtype.val) = _
  rw [← Measure.map_map hG measurable_subtype_coe,map_val_crossoverFreeWeylConeKernel_identity hT k,
    map_val_crossoverFreeWeylConeKernel hT k P]

set_option maxHeartbeats 2200000 in
theorem lintegral_crossoverConeHeatTransitionDensity_semigroup {S R : ℝ}
    (hS : 0<S) (hR : 0<R) (k : ℕ) (P Q : P[k+1]) :
    (∫⁻ Z, crossoverConeHeatTransitionDensity k R Z Q.val ∂crossoverFreeWeylConeKernel S k P) =
      crossoverConeHeatTransitionDensity k (S+R) P Q.val := by
  let I := crossoverConeDiagonalState (0:V[k+1])
  let A := crossoverPositiveConeCholeskyFactor k P
  let hA : IsUnit A := isUnit_choleskyFactor k P
  let F := crossoverConePositiveCongruence A hA
  let Q' := crossoverConePositiveCongruence A⁻¹ (Matrix.isUnit_nonsing_inv_iff.mpr hA) Q
  let H : M[k+1] → M[k+1] := crossoverConeFactorCongruence A
  let H' : M[k+1] → M[k+1] := crossoverConeFactorCongruence A⁻¹
  have hF : Measurable F := measurable_crossoverConePositiveCongruence A hA
  have hC : (F I) = P := by
    apply Subtype.ext
    have hI : I.val = 1 := by
      unfold I crossoverConeDiagonalState
      simp only [Pi.zero_apply,Real.exp_zero,Complex.ofReal_one,Matrix.diagonal_one]
    change (A*I.val)*Aᴴ = P.val
    rw [hI,mul_one,crossoverPositiveConeCholeskyFactor_gram k P]
  have hQ : Q.val = H Q'.val := by
    have hAA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA
    have h : H ∘ H' = crossoverConeFactorCongruence (1:M[k+1]) := by
      unfold H H'
      rw [crossoverConeFactorCongruence_comp,Matrix.mul_nonsing_inv A hAA]
    change Q.val = (H ∘ H') Q.val
    rw [h]
    change Q.val = ((1:M[k+1])*Q.val)*(1:M[k+1])ᴴ
    simp
  have hLaw : (crossoverFreeWeylConeKernel S k I).map F = crossoverFreeWeylConeKernel S k P :=
    map_crossoverConePositiveCongruence_crossoverFreeWeylConeKernel_identity hS k P
  rw [← hLaw,lintegral_map (measurable_crossoverConeHeatTransitionDensity_left k R Q.val) hF]
  calc
    _ = ∫⁻ Z, crossoverConeHeatTransitionDensity k R Z Q'.val ∂crossoverFreeWeylConeKernel S k I := by
      apply lintegral_congr
      intro Z
      rw [show Q.val = crossoverConeFactorCongruence A Q'.val from hQ]
      exact crossoverConeHeatTransitionDensity_congruence k R A hA Z Q'.val
    _ = crossoverConeIdentityHeatDensity k (S+R) Q'.val :=
      lintegral_crossoverConeHeatTransitionDensity_identity_semigroup hS hR k Q'
    _ = _ := by
      rw [← crossoverConeHeatTransitionDensity_identity k (S+R) Q'.val,← hC,hQ]
      exact (crossoverConeHeatTransitionDensity_congruence k (S+R) A hA I Q'.val).symm

end NHBandPoisson
