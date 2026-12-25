module

public import NHBandPoisson.CrossoverArcCompanionSpatialFrame
public import NHBandPoisson.CrossoverArcOrdinarySchurPalm
public import NHBandPoisson.JointSquareUnlabelled

/-! The two derivatives occurring in the spatial Schur guard can be
read off from the centered pinned matrix. -/

@[expose] public noncomputable section

open Matrix Polynomial

namespace NHBandPoisson

variable {k l m : ℕ}
local notation "I" => Site (1+k) (l+1)
local notation "R" => Fin 1 ⊕ Fin m
local notation "M" => Matrix R R ℂ

private theorem crossoverRingArcSpatialDiagonal_add
    (d : (Fin 1 ⊕ Fin m) ≃ I) (A : Finset (Fin (l+1))) (a : Fin (l+1)→ℂ) (ε z : ℂ) :
    Matrix.diagonal (crossoverRingArcOrdinaryOffset A a ε z ∘ d)+
      Matrix.diagonal (crossoverRingArcSpatialSite A a ε z ∘ d)=(ε*z) • (1:M) := by
  ext i j
  by_cases hij : i=j
  · subst j
    simpa only [Matrix.add_apply,Matrix.diagonal_apply_eq,Matrix.smul_apply,Matrix.one_apply_eq,
      smul_eq_mul,mul_one,Function.comp_apply] using
        crossoverRingArcOrdinaryOffset_add_spatialSite A a ε z (d i)
  · simp [hij,Matrix.one_apply_ne,Matrix.diagonal_apply_ne]

theorem derivative_eval_crossoverArcOrdinaryPencil_spatial
    (d : (Fin 1 ⊕ Fin m) ≃ I) (A : Finset (Fin (l+1))) (a : Fin (l+1)→ℂ) (ε z : ℂ) (X : M) :
    let Z := X+Matrix.diagonal (crossoverRingArcOrdinaryOffset A a ε z ∘ d)
    let Y := X-Matrix.diagonal (crossoverRingArcSpatialSite A a ε z ∘ d)
    (crossoverArcOrdinaryPencil ε (Z.submatrix d.symm d.symm)).derivative.eval z=
      (-1:ℂ)^(Fintype.card I)*(Y.charpoly.coeff 1*ε) := by
  intro Z Y
  have hZ : Z-(ε*z) • (1:M)=Y := by
    rw [← crossoverRingArcSpatialDiagonal_add d A a ε z]
    dsimp only [Z,Y]
    abel
  have hPoly : (Z.submatrix d.symm d.symm).charpoly=Z.charpoly := Matrix.charpoly_reindex d Z
  rw [derivative_eval_crossoverArcOrdinaryPencil_eq_charpoly,hPoly,
    ← charpoly_coeff_one_sub_smul,hZ]

theorem eval_crossoverRingArcPencilPolynomial_spatial_shift
    (d : (Fin 1 ⊕ Fin m) ≃ I) (A : Finset (Fin (l+1))) (a : Fin (l+1)→ℂ) (ε z w : ℂ) (X : M) :
    let Y := X-Matrix.diagonal (crossoverRingArcSpatialSite A a ε z ∘ d)
    let P := Matrix.diagonal (fun i : R ↦ if (d i).1∈A then (1:ℂ) else 0)
    (crossoverRingArcPencilPolynomial A (X.submatrix d.symm d.symm) a ε).eval (z+w)=
      (Y-(ε*w) • P).det := by
  intro Y P
  rw [eval_crossoverRingArcPencilPolynomial_shift,← Matrix.det_submatrix_equiv_self d
    (crossoverRingArcPinMatrix A (X.submatrix d.symm d.symm) a ε z-(ε*w) • crossoverRingArcProjection A)]
  congr 1
  ext i j
  by_cases hij : i=j
  · subst j
    by_cases hi : (d i).1∈A <;>
      simp [Y,P,crossoverRingArcSpatialSite,crossoverRingArcPinMatrix,crossoverRingArcProjection,
        Matrix.submatrix_apply,Matrix.sub_apply,Matrix.smul_apply,hi]
  · simp [Y,P,crossoverRingArcPinMatrix,crossoverRingArcProjection,Matrix.submatrix_apply,Matrix.sub_apply,
      Matrix.smul_apply,Matrix.diagonal_apply_ne _ hij,Matrix.diagonal_apply_ne _ (fun h ↦ hij (d.injective h))]

theorem derivative_eval_crossoverRingArcPencilPolynomial_spatial_mul_frameDet
    (d : (Fin 1 ⊕ Fin m) ≃ I) (A : Finset (Fin (l+1))) (a : Fin (l+1)→ℂ)
    (ε z : ℂ) (X Q : M)
    (hPin : ∀ i,((X-Matrix.diagonal (crossoverRingArcSpatialSite A a ε z ∘ d))*Q) i (Sum.inl 0)=0)
    (hQ : Q.det≠0) :
    let Y := X-Matrix.diagonal (crossoverRingArcSpatialSite A a ε z ∘ d)
    let P := Matrix.diagonal (fun i : R ↦ if (d i).1∈A then (1:ℂ) else 0)
    (crossoverRingArcPencilPolynomial A (X.submatrix d.symm d.symm) a ε).derivative.eval z*Q.det=
      -ε*(crossoverArcPinnedOutputMatrix Y P Q (Sum.inl 0) ε 0).det := by
  intro Y P
  let p := crossoverRingArcPencilPolynomial A (X.submatrix d.symm d.symm) a ε
  have hEval (w : ℂ) : p.eval (z+w)=(Y-(ε*w) • P).det :=
    eval_crossoverRingArcPencilPolynomial_spatial_shift d A a ε z w X
  have hY : Y.det=0 := by
    have h := det_crossoverArc_sub_source_mul_frameDet Y P Q (Sum.inl 0) ε 0 hPin
    simp only [mul_zero,zero_smul,sub_zero,zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_right hQ
  have hRoot : p.eval z=0 := by simpa only [add_zero,mul_zero,zero_smul,sub_zero,hY] using hEval 0
  have h := eval_divX_comp_add_mul_frameDet_eq_arcBorder p z 0 Y P Q (Sum.inl 0) ε hRoot hPin hEval
  have hDerivative : (p.comp (Polynomial.X+Polynomial.C z)).divX.eval 0=p.derivative.eval z := by
    let r := p.comp (Polynomial.X+Polynomial.C z)
    have he : r.derivative.eval 0=p.derivative.eval z := by simp [r,Polynomial.derivative_comp]
    rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative] at he
    rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_divX,zero_add]
    simpa only [zero_add,Nat.cast_zero,mul_one] using he
  rwa [hDerivative] at h

end NHBandPoisson
