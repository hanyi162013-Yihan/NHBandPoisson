module

public import NHBandPoisson.SchurFlagChartRecovery
public import Mathlib.LinearAlgebra.Matrix.Bilinear

/-! The frame-to-Gaussian-column Jacobian at a normalized base frame. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix BigOperators

namespace NHBandPoisson

variable {k m : ℕ}

def schurFlagFrameAssemblyDerivative (T : Matrix (Fin k) (Fin k) ℂ) :
    SchurFlagChartCoordinates k m →ₗ[ℂ] SchurFlagChartCoordinates k m :=
  let B := (mulRightLinearMap (Fin k) ℂ T).comp (schurFlagLowerDirection k m)
  let Y := (mulRightLinearMap (Fin m) ℂ T).comp (schurFlagComplementDirection k m)
  (schurFlagResidualReadout k m).comp ((B + schurFlagUpperDirection k m).prod Y)

theorem schurFlagFrameAssemblyDerivative_apply (T : Matrix (Fin k) (Fin k) ℂ)
    (u : SchurFlagChartCoordinates k m) :
    schurFlagFrameAssemblyDerivative T u = schurFlagResidualReadout k m
      (schurFlagLowerDirection k m u * T + schurFlagUpperDirection k m u,
        schurFlagComplementDirection k m u * T) := rfl

private def schurFlagFrameLowerAssembly (T : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (FlagLowerEntry k) (FlagLowerEntry k) ℂ :=
  .of fun p q ↦ if q.2.val = p.2.val then T q.1 p.1 else 0

private theorem det_schurFlagFrameLowerAssembly (T : Matrix (Fin k) (Fin k) ℂ)
    (hT : T.IsUpperTriangular) :
    (schurFlagFrameLowerAssembly T).det = ∏ p : FlagLowerEntry k, T p.1 p.1 := by
  let key (p : FlagLowerEntry k) : Fin k ×ₗ Fin k := toLex (p.1,p.2.val)
  have hkey : Function.Injective key := by
    intro a b h
    have he := toLex.injective h
    exact flagLowerPair_injective k (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))
  let _ : LinearOrder (FlagLowerEntry k) := LinearOrder.lift' key hkey
  have hTri : (schurFlagFrameLowerAssembly T)ᵀ.IsUpperTriangular := by
    intro p q h
    change key q < key p at h
    change toLex (q.1,q.2.val) < toLex (p.1,p.2.val) at h
    rw [Prod.Lex.toLex_lt_toLex] at h
    change (if p.2.val = q.2.val then T p.1 q.1 else 0) = 0
    rcases h with h | ⟨_,h⟩
    · simp only [hT h,ite_self]
    · simp [ne_of_gt h]
  rw [← Matrix.det_transpose (schurFlagFrameLowerAssembly T),Matrix.det_of_isUpperTriangular hTri]
  simp [schurFlagFrameLowerAssembly]

set_option maxHeartbeats 2000000 in
theorem det_schurFlagFrameAssemblyDerivative
    (T : Matrix (Fin k) (Fin k) ℂ) (hT : T.IsUpperTriangular) :
    LinearMap.det (schurFlagFrameAssemblyDerivative (m := m) T) =
      (∏ p : FlagLowerEntry k, T p.1 p.1) * ∏ j : Fin k, (T j j)^m := by
  let J := LinearMap.toMatrix' (schurFlagFrameAssemblyDerivative (m := m) T)
  let C := J.submatrix Sum.inr Sum.inl
  let D := schurFlagComplementDerivative (-T) (0 : Matrix (Fin m) (Fin m) ℂ)
  have hJ : J = Matrix.fromBlocks (Matrix.fromBlocks (schurFlagFrameLowerAssembly T) 0 0 D) 0 C 1 := by
    have he (i j : SchurFlagChartIndex k m) :
        J i j = schurFlagFrameAssemblyDerivative T (Pi.single j 1) i :=
      LinearMap.toMatrix'_apply _ _ _
    ext ((i | i) | i) ((j | j) | j)
    · rw [he,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₁]
      simp only [schurFlagFrameAssemblyDerivative_apply,schurFlagLowerDirection_single_lower,
        schurFlagComplementDirection_single_lower,schurFlagUpperDirection_single_lower,
        add_zero,Matrix.zero_mul]
      change (Matrix.single j.2.val j.1 (1 : ℂ) * T) i.2.val i.1 = _
      by_cases eq : j.2.val = i.2.val <;> simp [schurFlagFrameLowerAssembly,eq,Ne.symm]
    · rw [he,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂]
      simp [schurFlagFrameAssemblyDerivative_apply,schurFlagResidualReadout,
        schurFlagLowerDirection_single_complement]
    · rw [he,Matrix.fromBlocks_apply₁₂]
      simp only [schurFlagFrameAssemblyDerivative_apply,schurFlagLowerDirection_single_upper,
        schurFlagUpperDirection_single_upper,Matrix.zero_mul,zero_add]
      change Matrix.single j.2.val j.1 (1 : ℂ) i.2.val i.1 = 0
      apply Matrix.single_apply_of_ne
      intro h
      have hj : j.2.val ≤ j.1 := j.2.property
      have hi : i.1 < i.2.val := i.2.property
      exact not_lt_of_ge (h.1.symm.le.trans (hj.trans h.2.le)) hi
    · rw [he,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₂₁]
      simp [schurFlagFrameAssemblyDerivative_apply,schurFlagResidualReadout]
    · rw [he,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₂₂]
      simp only [schurFlagFrameAssemblyDerivative_apply,schurFlagComplementDirection_single_complement]
      change (Matrix.single j.2 j.1 (1 : ℂ) * T) i.2 i.1 =
        (if j.1 = i.1 then (0 : ℂ) else 0) - (if j.2 = i.2 then -T j.1 i.1 else 0)
      by_cases hj : j.2 = i.2 <;> simp [hj,Ne.symm]
    · rw [he,Matrix.fromBlocks_apply₁₂]
      simp [schurFlagFrameAssemblyDerivative_apply,schurFlagResidualReadout]
    · rfl
    · rfl
    · rw [he,Matrix.fromBlocks_apply₂₂]
      simp only [schurFlagFrameAssemblyDerivative_apply,schurFlagLowerDirection_single_upper,
        schurFlagUpperDirection_single_upper,Matrix.zero_mul,zero_add]
      change Matrix.single j.2.val j.1 (1 : ℂ) i.2.val i.1 = (1 : Matrix (FlagUpperEntry k) _ ℂ) i j
      have hji : j = i ↔ j.2.val = i.2.val ∧ j.1 = i.1 := by
        constructor
        · rintro rfl
          exact ⟨rfl,rfl⟩
        · rcases i with ⟨a,b,_⟩
          rcases j with ⟨c,d,_⟩
          rintro ⟨(hdb : d = b),(hca : c = a)⟩
          subst c
          subst d
          rfl
      rw [Matrix.single_apply,Matrix.one_apply]
      by_cases hij : i = j
      · subst j
        simp
      · have hn : ¬ (j.2.val = i.2.val ∧ j.1 = i.1) := fun he ↦ hij (hji.mpr he).symm
        rw [ite_eq_right hn,ite_eq_right hij]
  have hD : D.det = ∏ j : Fin k, (T j j)^m := by
    unfold D
    rw [schurFlagComplementDerivative_det _ _ (fun i j h ↦ by rw [Matrix.neg_apply,hT h,neg_zero])]
    apply Finset.prod_congr rfl
    intro j _
    simp
  rw [← LinearMap.det_toMatrix',show LinearMap.toMatrix'
    (schurFlagFrameAssemblyDerivative (m := m) T) = J from rfl,hJ,
    Matrix.det_fromBlocks_zero₁₂,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one,
    det_schurFlagFrameLowerAssembly T hT,hD]

end NHBandPoisson
