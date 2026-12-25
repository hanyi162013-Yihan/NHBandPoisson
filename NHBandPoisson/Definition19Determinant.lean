module

public import NHBandPoisson.CrossoverPhysicalTensorPaths
public import NHBandPoisson.CrossoverVolterraResponse

/-!
Definition 1.9. The physical response and the determinant of the
positive-sign path equation agree. Conjugation by diag(I,−I) exchanges
the two ODE signs and leaves the tensor weight invariant. Both arguments
can be carried out on [0,1], independently of extensions of the fields.
-/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "Fₖ" => Fin k
local notation "M" => Matrix Fₖ Fₖ ℂ
local notation "P" => Fₖ × Fₖ
local notation "H" => Matrix P P ℂ
local notation "B" => P ⊕ P
local notation "V" => Matrix B B ℂ
local notation "J" => Icc (0:ℝ) 1
local notation "r" => Fintype.card B
local notation "T" => Matrix (Fin r) (Fin r) ℂ
local notation "proj" => Set.projIcc (0:ℝ) 1 zero_le_one

private theorem definition19_reindex_continuous (f : ℝ → V) (g : C(unitInterval,T))
    (h : ∀ s : unitInterval, g s = (f s).submatrix
      (Fintype.equivFin B).symm (Fintype.equivFin B).symm) :
    ContinuousOn f J := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun s : unitInterval ↦ f s)
  let e := Fintype.equivFin B
  have he : (fun s : unitInterval ↦ (g s).submatrix e e) = (fun s : unitInterval ↦ f s) := by
    funext s
    rw [h s]
    ext i j
    simp [e,Matrix.submatrix_apply]
  rw [← he]
  exact g.continuous.matrix_submatrix e e

set_option maxHeartbeats 4000000 in
/-- The determinant factor B in Definition 1.9 for any solution Φ
of the stated initial value problem, including singular responses. -/
theorem definition19_determinant [NeZero k] (τ : ℝ) (D A : M) (a : ComplexUnitary Fₖ)
    (p : CrossoverPositiveGramPath k) (u : C(unitInterval,EuclideanSpace ℂ P))
    (F : ℝ → M) (U : ℝ → ComplexUnitary Fₖ)
    (hF : ∀ s : unitInterval, F s = p.val s)
    (hU : ∀ s : unitInterval, (U s).val = a.val*crossoverCompactAngularMatrix (u s))
    (Φ : ℝ → V) (hΦ : CrossoverPathSolves τ D A F U Φ) :
    let E := crossoverPhysicalTensorPaths a (crossoverTensorSource D A)
      (Real.sqrt (crossoverBrownianTime τ)) p u
    crossoverBlockEulerResponseDeterminant E.1 E.2 = crossoverPathDeterminant F U Φ := by
  intro E
  let _ : NeZero r := ⟨Fintype.card_ne_zero⟩
  let e := (Fintype.equivFin B).symm
  let toT : V →L[ℂ] T :=
    ({ toFun := fun Y ↦ Y.submatrix e e
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : V →ₗ[ℂ] T).toContinuousLinearMap
  have hMul (Y Z : V) : toT (Y*Z) = toT Y * toT Z :=
    (Matrix.submatrix_mul_equiv Y Z e e e).symm
  have hOne : toT (1:V) = 1 := Matrix.submatrix_one_equiv e
  let C (s : ℝ) := crossoverPathCoefficient τ D A (F s) (U s)
  let W (s : ℝ) : V := Matrix.fromBlocks (crossoverPositiveTensor (F s) (U s)) 0 0
    (crossoverInverseTensor (F s) (U s))
  have h₁ (s : unitInterval) : E.1 s = toT (-C s) := by
    unfold C crossoverPathCoefficient crossoverPositiveTensor crossoverInverseTensor
    rw [hF s,hU s,Matrix.fromBlocks_smul,smul_zero,Matrix.fromBlocks_neg,neg_zero]
    rfl
  have h₂ (s : unitInterval) : E.2 s = toT (W s) := by
    unfold W crossoverPositiveTensor crossoverInverseTensor
    rw [hF s,hU s]
    rfl
  have hC : ContinuousOn C J := by
    have h := definition19_reindex_continuous (fun t ↦ -C t) E.1 h₁
    change ContinuousOn (-C) J at h
    simpa only [neg_neg] using h.neg
  have hW : ContinuousOn W J := definition19_reindex_continuous W E.2 h₂
  let S := crossoverCausalSign k
  let Ψ (t : ℝ) := S*Φ t*S
  let R (t : ℝ) := toT (Ψ (proj t))
  have hΦc : ContinuousOn Φ J := fun s hs ↦ (hΦ.2 s hs).continuousWithinAt
  have hΨ : ContinuousOn Ψ J := (continuousOn_const.mul hΦc).mul continuousOn_const
  have hR : Continuous R := toT.continuous.comp
    (hΨ.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun t ↦ (proj t).property))
  have hs (t : ℝ) (ht : t ∈ J) : (proj t).val = t := by
    rw [projIcc_of_mem zero_le_one ht]
  have hSol (t : ℝ) (ht : t ∈ J) :
      R t = 1 + ∫ s in (0:ℝ)..t, E.1 (proj s) * R s := by
    have h : Ψ t = 1 + ∫ s in (0:ℝ)..t, (-C s) * Ψ s := by
      simpa only [Ψ,S,C,Matrix.mul_one,Matrix.neg_mul,intervalIntegral.integral_neg,sub_eq_add_neg]
        using crossoverCausal_response_integral τ D A F U Φ hΦ hC 1 t ht
    have hi : IntervalIntegrable (fun s ↦ (-C s)*Ψ s) volume 0 t :=
      ((hC.neg.mul hΨ).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    unfold R
    rw [hs t ht,h,map_add,hOne,← toT.intervalIntegral_comp_comm hi]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro s hst
    dsimp only
    rw [hMul,h₁,hs s ⟨hst.1,hst.2.trans ht.2⟩]
  rw [crossoverBlockEulerResponseDeterminant_eq_integral E.1 E.2 R hR hSol]
  have hI : IntervalIntegrable (fun s ↦ W s*Ψ s) volume 0 1 :=
    (hW.mul hΨ).intervalIntegrable_of_Icc zero_le_one
  have hEq : (∫ s in (0:ℝ)..1, E.2 (proj s)*R s) =
      toT (∫ s in (0:ℝ)..1, W s*Ψ s) := by
    rw [← toT.intervalIntegral_comp_comm hI]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro s ht
    dsimp only [R]
    rw [h₂,hs s ht,← hMul]
  have hMat : crossoverMatrixPathIntegral (fun s ↦ W s*Ψ s) = ∫ s in (0:ℝ)..1, W s*Ψ s := by
    ext i j
    let L : V →L[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
    exact L.intervalIntegral_comp_comm hI
  rw [hEq,← hMat]
  change ((crossoverMatrixPathIntegral (fun s ↦ W s*Ψ s)).submatrix e e).det = _
  rw [Matrix.det_submatrix_equiv_self]
  have h := crossoverCausal_response_det
    (fun s ↦ crossoverPositiveTensor (F s) (U s))
    (fun s ↦ crossoverInverseTensor (F s) (U s)) Φ (1:H) 1 (hW.mul hΦc)
  simpa only [one_smul,Matrix.fromBlocks_one,Matrix.one_mul,Matrix.mul_one,Matrix.det_one,
    one_pow,one_mul,W,Ψ,S,crossoverPathDeterminant] using h

end NHBandPoisson
