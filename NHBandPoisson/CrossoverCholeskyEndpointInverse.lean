module

public import NHBandPoisson.CrossoverCholeskySequentialHaar
public import NHBandPoisson.CrossoverConeEndpointChartRange

/-! Inversion of triangular factors gives inverse endpoint coordinates and
measurable, volume-preserving left translations. -/

@[expose] public noncomputable section

open Function Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k

private theorem crossoverCholeskyStateFromEndpoints_matrix_det_isUnit (k : ℕ) (p : Y[k]) :
    IsUnit (crossoverCholeskyStateFromEndpoints k p).2.det := by
  rw [det_crossoverCholeskyStateFromEndpoints]
  exact isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))

private theorem exists_crossoverCholeskyStateFromEndpoints_inv (k : ℕ) (p : Y[k]) :
    ∃ q : Y[k],(crossoverCholeskyStateFromEndpoints k q).2=
      (crossoverCholeskyStateFromEndpoints k p).2⁻¹ := by
  let S := crossoverCholeskyStateFromEndpoints k p
  obtain ⟨hL,hD⟩ := crossoverCholeskyStateFromEndpoints_lower_and_diag k p
  have hUnit := crossoverCholeskyStateFromEndpoints_matrix_det_isUnit k p
  let _ : Invertible S.2 := ((Matrix.isUnit_iff_isUnit_det _).mpr hUnit).invertible
  have hInv : S.2⁻¹.IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular hL
  have hPos (i : Fin (k+1)) : 0<S.2⁻¹ i i := by
    have hMul : (Real.exp (S.1 i):ℂ)*S.2⁻¹ i i=1 := by
      rw [← hD i,← ginibreLowerTriangular_mul_diag _ _ hL hInv, Matrix.mul_nonsing_inv _ hUnit,Matrix.one_apply_eq]
    have hEq : S.2⁻¹ i i=(Real.exp (-S.1 i):ℂ) := by
      apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (S.1 i)))
      rw [hMul,← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one]
    rw [hEq]
    exact Complex.pos_iff.mpr ⟨Real.exp_pos _,rfl⟩
  obtain ⟨q,hq⟩ := exists_crossoverCholeskyStateFromEndpoints_of_lower S.2⁻¹ hInv hPos
  exact ⟨q,congrArg Prod.snd hq⟩

def crossoverCholeskyEndpointMatrix (k : ℕ) (p : Y[k]) : M[k+1] :=
  (crossoverCholeskyStateFromEndpoints k p).2

theorem measurableEmbedding_crossoverCholeskyEndpointMatrix (k : ℕ) :
    MeasurableEmbedding (crossoverCholeskyEndpointMatrix k) :=
  (continuous_crossoverCholeskyStateFromEndpoints k).snd.measurableEmbedding
    (injective_crossoverCholeskyStateFromEndpoints_matrix k)

theorem continuous_of_continuous_crossoverCholeskyEndpointMatrix (k : ℕ)
    {Z : Type*} [TopologicalSpace Z] (f : Z→Y[k])
    (hf : Continuous (crossoverCholeskyEndpointMatrix k ∘ f)) : Continuous f := by
  induction k with
  | zero =>
    have hRe : Continuous (fun z ↦ ((crossoverCholeskyEndpointMatrix 0 (f z)) 0 0).re) :=
      Complex.continuous_re.comp (hf.matrix_elem 0 0)
    simpa only [crossoverCholeskyEndpointMatrix,crossoverCholeskyStateFromEndpoints,
      Complex.ofReal_re,Real.log_exp] using hRe.log (fun z ↦ Real.exp_ne_zero (f z))
  | succ k ih =>
    let j := k+1
    let A := crossoverCholeskyEndpointMatrix (k+1) ∘ f
    let B (z : Z) := crossoverCholeskyEndpointMatrix k (f z).1
    let R (z : Z) (i : Fin j) := A z (Fin.last j) i.castSucc
    let U (z : Z) := crossoverConjugateShearReadout (f z).2.2
    have hB_eq (z : Z) : (A z).submatrix Fin.castSucc Fin.castSucc=B z := by
      ext a b
      simp [A,B,crossoverCholeskyEndpointMatrix,crossoverCholeskyStateFromEndpoints,
        crossoverCholeskyTerminalStateExtend,crossoverTriangularRowMatrix,Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_castSucc]
    have hB : Continuous B := (hf.matrix_submatrix Fin.castSucc Fin.castSucc).congr hB_eq
    have h₁ := ih (fun z ↦ (f z).1) hB
    have hLast (z : Z) : (A z (Fin.last j) (Fin.last j)).re=Real.exp (f z).2.1 := by
      simp [A,j,crossoverCholeskyEndpointMatrix,crossoverCholeskyStateFromEndpoints,
        crossoverCholeskyTerminalStateExtend,crossoverTriangularRowMatrix,Matrix.submatrix_apply,
        finSumFinEquiv_symm_last]
      rw [← Complex.ofReal_exp,Complex.ofReal_re]
    have h₂ : Continuous (fun z ↦ (f z).2.1) := by
      have hLog := (Complex.continuous_re.comp (hf.matrix_elem (Fin.last j) (Fin.last j))).log
        (fun z ↦ by change (A z (Fin.last j) (Fin.last j)).re ≠ 0; rw [hLast]; exact Real.exp_ne_zero _)
      exact hLog.congr (fun z ↦ by change Real.log ((A z _ _).re)=_; rw [hLast,Real.log_exp])
    have hInv : Continuous (fun z ↦ (B z)⁻¹) := by
      apply continuous_iff_continuousAt.mpr
      intro z
      apply (continuousAt_matrix_inv (B z) ?_).comp (f:=B) hB.continuousAt
      rw [show (Ring.inverse : ℂ→ℂ)=Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ (crossoverCholeskyStateFromEndpoints_matrix_det_isUnit k (f z).1).ne_zero
    have hR : Continuous R := continuous_pi fun i ↦ hf.matrix_elem (Fin.last j) i.castSucc
    have hU_eq (z : Z) : R z ᵥ* (B z)⁻¹=U z := by
      have hRow : R z=U z ᵥ* B z := by
        funext i
        simp [R,A,U,B,j,crossoverCholeskyEndpointMatrix,crossoverCholeskyStateFromEndpoints,
          crossoverCholeskyTerminalStateExtend,crossoverTriangularRowMatrix,Matrix.submatrix_apply,
          finSumFinEquiv_symm_apply_castSucc,finSumFinEquiv_symm_last]
      have hUnit : IsUnit (B z).det := crossoverCholeskyStateFromEndpoints_matrix_det_isUnit k (f z).1
      rw [hRow,Matrix.vecMul_vecMul,Matrix.mul_nonsing_inv _ hUnit,Matrix.vecMul_one]
    have hU : Continuous U := (hR.matrix_vecMul hInv).congr hU_eq
    have h₃ : Continuous (fun z ↦ (f z).2.2) := by
      apply ((PiLp.continuous_toLp 2 (fun _ : Fin j×Fin 2 ↦ ℝ)).comp
        (continuous_pi (f:=fun z a ↦ if a.2=0 then (U z a.1).re else -(U z a.1).im) ?_)).congr
      · intro z
        ext ⟨a,b⟩
        fin_cases b <;> simp [U,crossoverConjugateShearReadout]
      · intro a
        split_ifs
        · exact Complex.continuous_re.comp ((continuous_apply a.1).comp hU)
        · exact (Complex.continuous_im.comp ((continuous_apply a.1).comp hU)).neg
    exact h₁.prodMk (h₂.prodMk h₃)

def crossoverCholeskyEndpointInv (k : ℕ) (p : Y[k]) : Y[k] :=
  let _ : Nonempty Y[k] := ⟨crossoverCholeskyEndpointZero k⟩
  (measurableEmbedding_crossoverCholeskyEndpointMatrix k).invFun (crossoverCholeskyEndpointMatrix k p)⁻¹

theorem crossoverCholeskyEndpointInv_matrix (k : ℕ) (p : Y[k]) :
    (crossoverCholeskyStateFromEndpoints k (crossoverCholeskyEndpointInv k p)).2=
      (crossoverCholeskyStateFromEndpoints k p).2⁻¹ := by
  let _ : Nonempty Y[k] := ⟨crossoverCholeskyEndpointZero k⟩
  obtain ⟨q,hq⟩ := exists_crossoverCholeskyStateFromEndpoints_inv k p
  change crossoverCholeskyEndpointMatrix k q=(crossoverCholeskyEndpointMatrix k p)⁻¹ at hq
  change crossoverCholeskyEndpointMatrix k (crossoverCholeskyEndpointInv k p)=
    (crossoverCholeskyEndpointMatrix k p)⁻¹
  unfold crossoverCholeskyEndpointInv
  rw [← hq,(measurableEmbedding_crossoverCholeskyEndpointMatrix k).leftInverse_invFun q]

theorem continuous_crossoverCholeskyEndpointMatrix_inv (k : ℕ) :
    Continuous (fun p : Y[k] ↦ (crossoverCholeskyStateFromEndpoints k p).2⁻¹) := by
  let A := crossoverCholeskyEndpointMatrix k
  have hA : Continuous A := (continuous_crossoverCholeskyStateFromEndpoints k).snd
  apply continuous_iff_continuousAt.mpr
  intro p
  apply (continuousAt_matrix_inv (A p) ?_).comp (f:=A) hA.continuousAt
  rw [show (Ring.inverse : ℂ→ℂ)=Inv.inv from funext Ring.inverse_eq_inv]
  exact continuousAt_inv₀ (crossoverCholeskyStateFromEndpoints_matrix_det_isUnit k p).ne_zero

theorem measurable_crossoverCholeskyEndpointInv (k : ℕ) :
    Measurable (crossoverCholeskyEndpointInv k) := by
  let _ : Nonempty Y[k] := ⟨crossoverCholeskyEndpointZero k⟩
  exact (measurableEmbedding_crossoverCholeskyEndpointMatrix k).measurable_invFun.comp
    (continuous_crossoverCholeskyEndpointMatrix_inv k).measurable

theorem continuous_crossoverCholeskyEndpointInv (k : ℕ) :
    Continuous (crossoverCholeskyEndpointInv k) := by
  apply continuous_of_continuous_crossoverCholeskyEndpointMatrix
  exact (continuous_crossoverCholeskyEndpointMatrix_inv k).congr
    (fun p ↦ (crossoverCholeskyEndpointInv_matrix k p).symm)

theorem crossoverCholeskyEndpointLeftTranslate_inv_cancel (k : ℕ) (p q : Y[k]) :
    crossoverCholeskyEndpointLeftTranslate k (crossoverCholeskyEndpointInv k p)
        (crossoverCholeskyEndpointLeftTranslate k p q)=q := by
  apply injective_crossoverCholeskyStateFromEndpoints_matrix k
  simp only [crossoverCholeskyEndpointLeftTranslate_matrix,crossoverCholeskyEndpointInv_matrix,← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (crossoverCholeskyStateFromEndpoints_matrix_det_isUnit k p),Matrix.one_mul]

theorem crossoverCholeskyEndpointLeftTranslate_cancel_inv (k : ℕ) (p q : Y[k]) :
    crossoverCholeskyEndpointLeftTranslate k p
        (crossoverCholeskyEndpointLeftTranslate k (crossoverCholeskyEndpointInv k p) q)=q := by
  apply injective_crossoverCholeskyStateFromEndpoints_matrix k
  simp only [crossoverCholeskyEndpointLeftTranslate_matrix,crossoverCholeskyEndpointInv_matrix,← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (crossoverCholeskyStateFromEndpoints_matrix_det_isUnit k p),Matrix.one_mul]

def crossoverCholeskyEndpointLeftTranslation (k : ℕ) (p : Y[k]) : Y[k] ≃ᵐ Y[k] where
  toFun := crossoverCholeskyEndpointLeftTranslate k p
  invFun := crossoverCholeskyEndpointLeftTranslate k (crossoverCholeskyEndpointInv k p)
  left_inv := crossoverCholeskyEndpointLeftTranslate_inv_cancel k p
  right_inv := crossoverCholeskyEndpointLeftTranslate_cancel_inv k p
  measurable_toFun := measurable_crossoverCholeskyEndpointLeftTranslate k p
  measurable_invFun := measurable_crossoverCholeskyEndpointLeftTranslate k (crossoverCholeskyEndpointInv k p)

theorem measurePreserving_crossoverCholeskyEndpointLeftTranslation (k : ℕ) (p : Y[k]) :
    MeasurePreserving (crossoverCholeskyEndpointLeftTranslation k p)
      (crossoverCholeskySequentialHaarMeasure k) (crossoverCholeskySequentialHaarMeasure k) :=
  ⟨(crossoverCholeskyEndpointLeftTranslation k p).measurable,
    map_crossoverCholeskyEndpointLeftTranslate_haar k p⟩

end NHBandPoisson
