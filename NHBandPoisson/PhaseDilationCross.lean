module

public import NHBandPoisson.PhaseDilationCommutation
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The compressed one-coordinate relation in inner-product form. -/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace NHBandPoisson

noncomputable def phasePositivePolynomialRange (D : ℕ) (a : ℝ) : Submodule ℂ (Lp ℂ 2 (phaseAngleLaw a)) :=
  (LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (D+1) ↦ ℂ) 0)).map
    (phasePolynomialToLp D a)

theorem mem_phasePositivePolynomialRange_iff (D : ℕ) (a : ℝ) (x : Lp ℂ 2 (phaseAngleLaw a)) :
    x∈phasePositivePolynomialRange D a ↔ ∃ p : Fin (D+1) → ℂ, p 0=0 ∧ phasePolynomialToLp D a p=x := by
  rfl

theorem inner_phaseDilationOperator_compensated (D : ℕ) {a : ℝ} (ha : 0≤a) (t : ℝ)
    (x y : Lp ℂ 2 (phaseAngleLaw a)) (hx : x∈phasePositivePolynomialRange D a) :
    ⟪phaseDilationOperator D ha (t:ℂ) x,phaseAngleMulUnitary a y⟫_ℂ=
      (t:ℂ)*⟪(phaseAngleMulUnitary a).symm x,(phaseDilationOperator D ha (t:ℂ)).adjoint y⟫_ℂ := by
  obtain ⟨p,hp,rfl⟩ := (mem_phasePositivePolynomialRange_iff D a x).mp hx
  rw [phaseDilationOperator_mul_comm_of_const_zero D ha (t:ℂ) p hp,inner_smul_left (𝕜 := ℂ),
    Complex.conj_ofReal,LinearIsometryEquiv.inner_map_map,ContinuousLinearMap.adjoint_inner_right]

noncomputable def phaseDilationWithPhase (D : ℕ) {a : ℝ} (ha : 0≤a) (t : ℂ) :
    Lp ℂ 2 (phaseAngleLaw a) →L[ℂ] Lp ℂ 2 (phaseAngleLaw a) :=
  (phaseAngleMulUnitary a : Lp ℂ 2 (phaseAngleLaw a) →L[ℂ] Lp ℂ 2 (phaseAngleLaw a)).comp
    (phaseDilationOperator D ha t)

theorem phaseDilationWithPhase_apply (D : ℕ) {a : ℝ} (ha : 0≤a) (t : ℂ)
    (x : Lp ℂ 2 (phaseAngleLaw a)) :
    phaseDilationWithPhase D ha t x=phaseAngleMulUnitary a (phaseDilationOperator D ha t x) :=
  rfl

theorem norm_phaseDilationWithPhase_le (D : ℕ) {a : ℝ} (ha : 0≤a) {t : ℂ} (ht : ‖t‖≤2) :
    ‖phaseDilationWithPhase D ha t‖≤Real.sqrt (phaseDilationSquareBound D a) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  rw [phaseDilationWithPhase_apply,LinearIsometryEquiv.norm_map]
  exact ((phaseDilationOperator D ha t).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (norm_phaseDilationOperator_le D ha ht) (norm_nonneg x))

theorem inner_phaseDilationWithPhase_compensated (D : ℕ) {a : ℝ} (ha : 0≤a) (t : ℝ)
    (x y : Lp ℂ 2 (phaseAngleLaw a)) (hx : x∈phasePositivePolynomialRange D a) :
    ⟪phaseDilationWithPhase D ha (t:ℂ) x,phaseAngleMulUnitary a y⟫_ℂ=
      (t:ℂ)*⟪(phaseAngleMulUnitary a).symm x,(phaseDilationWithPhase D ha (t:ℂ)).adjoint y⟫_ℂ := by
  let M := phaseAngleMulUnitary a
  have h := inner_phaseDilationOperator_compensated D ha t x (M.symm y) hx
  rw [show phaseAngleMulUnitary a (M.symm y)=y from M.apply_symm_apply y] at h
  rw [phaseDilationWithPhase_apply,LinearIsometryEquiv.inner_map_map]
  unfold phaseDilationWithPhase
  rw [ContinuousLinearMap.adjoint_comp,LinearIsometryEquiv.adjoint_eq_symm,
    ContinuousLinearMap.comp_apply]
  exact h

end NHBandPoisson
