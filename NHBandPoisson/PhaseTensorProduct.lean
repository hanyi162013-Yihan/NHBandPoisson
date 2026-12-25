module

public import NHBandPoisson.PhaseDilationCross
public import NHBandPoisson.PhasePrefixTensor

/-! Iterated algebraic tensor products of the single-phase (L^2) spaces.
The tensor norm is the product (L^2) norm on finite sums of products. -/

@[expose] public section

open MeasureTheory
open scoped TensorProduct InnerProductSpace

namespace NHBandPoisson

structure ComplexInnerSpace where
  carrier : Type
  [normed : NormedAddCommGroup carrier]
  [innerProduct : InnerProductSpace ℂ carrier]

instance : CoeSort ComplexInnerSpace Type := ⟨ComplexInnerSpace.carrier⟩

attribute [instance] ComplexInnerSpace.normed ComplexInnerSpace.innerProduct

@[reducible] noncomputable def phaseTensorProduct : (n : ℕ) → (Fin n → ℝ) → ComplexInnerSpace
  | 0, _ => ⟨ℂ⟩
  | n+1, a => ⟨Lp ℂ 2 (phaseAngleLaw (a 0)) ⊗[ℂ] phaseTensorProduct n (fun i ↦ a i.succ)⟩

noncomputable def phaseTensorPositivePolynomialRange (D : ℕ) :
    (n : ℕ) → (a : Fin n → ℝ) → Submodule ℂ (phaseTensorProduct n a)
  | 0, _ => ⊤
  | n+1, a =>
      phaseTensorSubmodule (phasePositivePolynomialRange D (a 0))
        (phaseTensorPositivePolynomialRange D n (fun i ↦ a i.succ))

noncomputable def phaseTensorPrefixMaps (D : ℕ) (t : ℂ) :
    (n : ℕ) → (a : Fin n → ℝ) → (∀ i, 0≤a i) →
      Fin n → phaseTensorProduct n a →L[ℂ] phaseTensorProduct n a
  | 0, _, _ => Fin.elim0
  | n+1, a, ha =>
      phasePrefixTensorMaps (phaseAngleMulUnitary (a 0)).toLinearIsometry.toContinuousLinearMap
        (phaseDilationWithPhase D (ha 0) t)
        (phaseTensorPrefixMaps D t n (fun i ↦ a i.succ) (fun i ↦ ha i.succ))

noncomputable def phaseTensorPrefixDual (D : ℕ) (t : ℝ) :
    (n : ℕ) → (a : Fin n → ℝ) → (∀ i, 0≤a i) →
      Fin n → phaseTensorProduct n a →L[ℂ] phaseTensorProduct n a
  | 0, _, _ => Fin.elim0
  | n+1, a, ha =>
      phasePrefixTensorMaps (phaseAngleMulUnitary (a 0)).symm.toLinearIsometry.toContinuousLinearMap
        (phaseDilationWithPhase D (ha 0) (t:ℂ)).adjoint
        (phaseTensorPrefixDual D t n (fun i ↦ a i.succ) (fun i ↦ ha i.succ))

theorem inner_phaseTensorPrefixMaps_eq_dual (D : ℕ) (t : ℝ)
    (n : ℕ) (a : Fin n → ℝ) (ha : ∀ i, 0≤a i)
    (j : Fin n) (x y : phaseTensorProduct n a) :
    ⟪phaseTensorPrefixMaps D (t:ℂ) n a ha j x,y⟫_ℂ=
      ⟪x,phaseTensorPrefixDual D t n a ha j y⟫_ℂ := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [phaseTensorPrefixMaps,phaseTensorPrefixDual]
    apply inner_phasePrefixTensorMaps_eq_of_pair _ _ _ _ _ _ ?_ ?_ ?_ j x y
    · intro p q
      let M := phaseAngleMulUnitary (a 0)
      change ⟪M p,q⟫_ℂ=⟪p,M.symm q⟫_ℂ
      conv_lhs => rw [← M.apply_symm_apply q,M.inner_map_map]
    · intro p q
      exact (ContinuousLinearMap.adjoint_inner_right _ p q).symm
    · exact ih _ _

theorem inner_phaseTensorPrefixMaps_compensated (D : ℕ) (t : ℝ)
    (n : ℕ) (a : Fin n → ℝ) (ha : ∀ i, 0≤a i)
    (i j : Fin n) (hij : i≠j) (x y : phaseTensorProduct n a)
    (hx : x∈phaseTensorPositivePolynomialRange D n a)
    (hy : y∈phaseTensorPositivePolynomialRange D n a) :
    ⟪phaseTensorPrefixMaps D (t:ℂ) n a ha i x,phaseTensorPrefixMaps D (t:ℂ) n a ha j y⟫_ℂ=
      (t:ℂ)*⟪phaseTensorPrefixDual D t n a ha j x,phaseTensorPrefixDual D t n a ha i y⟫_ℂ := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [phaseTensorPositivePolynomialRange] at hx hy
    rw [phaseTensorPrefixMaps,phaseTensorPrefixDual]
    apply inner_phasePrefixTensorMaps_compensated _ _ _ _ _ _ _ _ ?_ ?_ ?_ i j hij x hx y hy
    · exact fun p hp q _ ↦ inner_phaseDilationWithPhase_compensated D (ha 0) t p q hp
    · exact inner_phaseTensorPrefixMaps_eq_dual D t n _ _
    · exact fun i' j' hij' p hp q hq ↦ ih _ _ i' j' hij' p q hp hq

theorem norm_phaseTensorPrefixMaps_le (D : ℕ) {t : ℂ} (ht : ‖t‖≤2)
    (n : ℕ) (a : Fin n → ℝ) (ha : ∀ i, 0≤a i) (j : Fin n) :
    ‖phaseTensorPrefixMaps D t n a ha j‖≤Real.sqrt (phaseDilationSquareBound D (a j)) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [phaseTensorPrefixMaps]
    let M := phaseAngleMulUnitary (a 0)
    have hM : ‖M.toLinearIsometry.toContinuousLinearMap‖≤1 :=
      M.toLinearIsometry.norm_toContinuousLinearMap_le
    have h := norm_phasePrefixTensorMaps_le _ _
      (phaseTensorPrefixMaps D t n (fun i ↦ a i.succ) (fun i ↦ ha i.succ)) hM _
      (norm_phaseDilationWithPhase_le D (ha 0) ht)
      (fun i ↦ Real.sqrt (phaseDilationSquareBound D (a i.succ)))
      (ih (fun i ↦ a i.succ) (fun i ↦ ha i.succ)) j
    refine h.trans_eq ?_
    refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp

theorem norm_phaseTensorPrefixDual_le (D : ℕ) {t : ℝ} (ht : ‖(t:ℂ)‖≤2)
    (n : ℕ) (a : Fin n → ℝ) (ha : ∀ i, 0≤a i) (j : Fin n) :
    ‖phaseTensorPrefixDual D t n a ha j‖≤Real.sqrt (phaseDilationSquareBound D (a j)) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [phaseTensorPrefixDual]
    let M := (phaseAngleMulUnitary (a 0)).symm
    have hM : ‖M.toLinearIsometry.toContinuousLinearMap‖≤1 :=
      M.toLinearIsometry.norm_toContinuousLinearMap_le
    have hR : ‖(phaseDilationWithPhase D (ha 0) (t:ℂ)).adjoint‖≤
        Real.sqrt (phaseDilationSquareBound D (a 0)) := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact norm_phaseDilationWithPhase_le D (ha 0) ht
    have h := norm_phasePrefixTensorMaps_le _ _
      (phaseTensorPrefixDual D t n (fun i ↦ a i.succ) (fun i ↦ ha i.succ)) hM _ hR
      (fun i ↦ Real.sqrt (phaseDilationSquareBound D (a i.succ)))
      (ih (fun i ↦ a i.succ) (fun i ↦ ha i.succ)) j
    refine h.trans_eq ?_
    refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp

theorem sq_norm_sum_phaseTensorPrefixMaps_le (D : ℕ) {t : ℝ} (ht : t≤0) (ht' : ‖(t:ℂ)‖≤2)
    (n : ℕ) (a : Fin n → ℝ) (ha : ∀ i, 0≤a i) (v : Fin n → ℂ)
    (x : phaseTensorProduct n a) (hx : x∈phaseTensorPositivePolynomialRange D n a) :
    ‖∑ i, v i • phaseTensorPrefixMaps D (t:ℂ) n a ha i x‖^2≤
      (1-t)*(∑ i, ‖v i‖^2*phaseDilationSquareBound D (a i))*‖x‖^2 := by
  let N (i : Fin n) := Real.sqrt (phaseDilationSquareBound D (a i))
  have hA (i : Fin n) : ‖phaseTensorPrefixMaps D (t:ℂ) n a ha i x‖≤N i*‖x‖ :=
    ((phaseTensorPrefixMaps D (t:ℂ) n a ha i).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (norm_phaseTensorPrefixMaps_le D ht' n a ha i) (norm_nonneg _))
  have hB (i : Fin n) : ‖phaseTensorPrefixDual D t n a ha i x‖≤N i*‖x‖ :=
    ((phaseTensorPrefixDual D t n a ha i).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (norm_phaseTensorPrefixDual_le D ht' n a ha i) (norm_nonneg _))
  have h := sq_norm_weighted_pairSum_le N v x t ht hA hB
    (fun i j hij ↦ inner_phaseTensorPrefixMaps_compensated D t n a ha i j hij x x hx hx)
  simpa only [N,Real.sq_sqrt (phaseDilationSquareBound_nonneg D (ha _))] using h

end NHBandPoisson
