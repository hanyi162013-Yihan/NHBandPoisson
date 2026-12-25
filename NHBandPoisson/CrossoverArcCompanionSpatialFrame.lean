module

public import NHBandPoisson.CrossoverArcCompanionOrdinary
public import NHBandPoisson.CrossoverArcSpatialCofactorReadout
public import NHBandPoisson.CrossoverArcOrdinaryPalmMoments

/-! The ordinary companion denominator cancels the Schur determinant
tilt, leaving the spatially shifted arc border. -/

@[expose] public noncomputable section

open Matrix Polynomial MeasureTheory
open scoped ENNReal ComplexConjugate

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "J" => Fin (l+1)
local notation "I" => Site (1+k) (l+1)
local notation "M" => BandMatrix (1+k) (l+1)
local notation "U" => ComplexUnitary R

def crossoverRingArcSpatialSite (A : Finset J) (a : J→ℂ) (ε u : ℂ) (i : I) : ℂ :=
  ε*(a i.1+if i.1∈A then u else 0)

theorem crossoverRingArcOrdinaryOffset_add_spatialSite
    (A : Finset J) (a : J→ℂ) (ε u : ℂ) (i : I) :
    crossoverRingArcOrdinaryOffset A a ε u i+crossoverRingArcSpatialSite A a ε u i=ε*u := by
  unfold crossoverRingArcOrdinaryOffset crossoverRingArcSpatialSite
  split_ifs <;> ring

set_option maxHeartbeats 3100000 in
theorem crossoverRingArcOrdinaryCompanionReadout_spatial_detTilt
    (d : (Fin 1⊕Fin m)≃I) (A : Finset J) (a : J→ℂ) {ε : ℂ} (hε : ε≠0)
    (z w : ℂ) (b : ℂ→ℂ) (ψ : ℂ→ℝ≥0∞) (X : Matrix R R ℂ) (u : U)
    (hPin : ∀ i,((X-Matrix.diagonal (crossoverRingArcSpatialSite A a ε z ∘ d))*u.val) i (Sum.inl 0)=0) :
    let δ := crossoverRingArcOrdinaryOffset A a ε z ∘ d
    let Y := X-Matrix.diagonal (crossoverRingArcSpatialSite A a ε z ∘ d)
    let P := Matrix.diagonal (fun i : R ↦ if (d i).1∈A then (1:ℂ) else 0)
    let Z := X+Matrix.diagonal δ
    let p := crossoverRingArcPencilPolynomial A (X.submatrix d.symm d.symm) a ε
    let q := crossoverArcOrdinaryPencil ε (Z.submatrix d.symm d.symm)
    ENNReal.ofReal (‖((schurFlagComplementColumns u)ᴴ*Y*schurFlagComplementColumns u).det‖^2)*
        crossoverRingArcOrdinaryCompanionReadout A a ε w b ψ (Z.submatrix d.symm d.symm,z)=
      if p.derivative.eval z=0 ∨ q.derivative.eval z=0 then 0 else
        ψ z*ENNReal.ofReal (‖Complex.exp (-w*conj (b z))*
          (crossoverArcPinnedOutputMatrix Y P u.val (Sum.inl 0) ε w).det‖^2) := by
  intro δ Y P Z p q
  let N (w : ℂ) := (crossoverArcPinnedOutputMatrix Y P u.val (Sum.inl 0) ε w).det
  let D := ((Y*u.val).updateCol (Sum.inl 0) (u.val.col (Sum.inl 0))).det
  have hU : u.val.det≠0 := norm_ne_zero_iff.mp (by rw [norm_det_complexUnitary_eq_one]; norm_num)
  have hZd : Z-(ε*z) • (1:Matrix R R ℂ)=Y := by
    have hδ : Matrix.diagonal δ+Matrix.diagonal (crossoverRingArcSpatialSite A a ε z ∘ d)=
        (ε*z) • (1:Matrix R R ℂ) := by
      ext i j
      by_cases hij : i=j
      · subst j
        simp only [Matrix.add_apply,Matrix.diagonal_apply_eq,Matrix.smul_apply,Matrix.one_apply_eq,
          smul_eq_mul,mul_one,δ,Function.comp_apply]
        exact crossoverRingArcOrdinaryOffset_add_spatialSite A a ε z (d i)
      · simp [Matrix.diagonal_apply_ne _ hij,Matrix.one_apply_ne hij]
    unfold Z Y
    rw [← hδ]
    abel
  have hX : (Z.submatrix d.symm d.symm)-Matrix.diagonal (crossoverRingArcOrdinaryOffset A a ε z)=
      X.submatrix d.symm d.symm := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp [Z,δ,Matrix.sub_apply,Matrix.add_apply,Matrix.submatrix_apply]
    · simp [Z,Matrix.sub_apply,Matrix.add_apply,Matrix.submatrix_apply,Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (fun h ↦ hij (d.symm.injective h))]
  have hp (v : ℂ) : p.eval (z+v)=(Y-(ε*v) • P).det := by
    unfold p
    rw [eval_crossoverRingArcPencilPolynomial_shift,← Matrix.det_submatrix_equiv_self d
      (crossoverRingArcPinMatrix A (X.submatrix d.symm d.symm) a ε z-(ε*v) • crossoverRingArcProjection A)]
    congr 1
    ext i j
    by_cases hij : i=j
    · subst j
      by_cases hi : (d i).1∈A <;>
        simp [Y,P,crossoverRingArcSpatialSite,crossoverRingArcPinMatrix,crossoverRingArcProjection,
          Matrix.submatrix_apply,Matrix.sub_apply,Matrix.smul_apply,hi]
    · simp [Y,P,crossoverRingArcPinMatrix,crossoverRingArcProjection,Matrix.submatrix_apply,Matrix.sub_apply,
        Matrix.smul_apply,Matrix.diagonal_apply_ne _ hij,Matrix.diagonal_apply_ne _ (fun h ↦ hij (d.injective h))]
  have hq (v : ℂ) : q.eval (z+v)=(Y-(ε*v) • (1:Matrix R R ℂ)).det := by
    unfold q
    rw [crossoverArcOrdinaryPencil_eq_fullArc,eval_crossoverRingArcPencilPolynomial,
      ← Matrix.det_submatrix_equiv_self d]
    have hOne : (Matrix.diagonal (fun i : I ↦ (0:ℂ)+(if i.1∈(Finset.univ : Finset J) then z+v else 0))).submatrix d d=
        (z+v) • (1:Matrix R R ℂ) := by
      ext i j
      by_cases hij : i=j <;> simp [hij,Matrix.submatrix_apply,Matrix.one_apply_ne,
        show d i=d j ↔ i=j from d.injective.eq_iff]
    have hSub :
        ((Z.submatrix d.symm d.symm)-ε • Matrix.diagonal (fun i : I ↦ (0:ℂ)+
          (if i.1∈(Finset.univ : Finset J) then z+v else 0))).submatrix d d=
        Z-ε • (z+v) • (1:Matrix R R ℂ) := by
      change (Z.submatrix d.symm d.symm).submatrix d d-ε •
        (Matrix.diagonal (fun i : I ↦ (0:ℂ)+
          (if i.1∈(Finset.univ : Finset J) then z+v else 0))).submatrix d d=_
      rw [hOne,Matrix.submatrix_submatrix,d.symm_comp_self]
      rfl
    rw [hSub,← hZd,smul_smul,mul_add,add_smul,sub_sub]
  have hZero : Y.det=0 := by
    have h := det_crossoverArc_sub_source_mul_frameDet Y P u.val (Sum.inl 0) ε 0 hPin
    simpa only [mul_zero,zero_smul,sub_zero,zero_mul,mul_eq_zero,or_iff_left hU] using h
  have hp₀ : p.eval z=0 := by simpa only [add_zero,mul_zero,zero_smul,sub_zero] using (hp 0).trans (by simp [hZero])
  have hq₀ : q.eval z=0 := by simpa only [add_zero,mul_zero,zero_smul,sub_zero] using (hq 0).trans (by simp [hZero])
  have hN := eval_divX_comp_add_mul_frameDet_eq_arcBorder p z w Y P u.val (Sum.inl 0) ε hp₀ hPin hp
  have hD := eval_divX_comp_add_mul_frameDet_eq_arcBorder q z 0 Y 1 u.val (Sum.inl 0) ε hq₀ hPin hq
  have hF : (q.comp (Polynomial.X+Polynomial.C z)).divX.eval 0=q.derivative.eval z := by
    let r := q.comp (Polynomial.X+Polynomial.C z)
    have he : r.derivative.eval 0=q.derivative.eval z := by simp [r,Polynomial.derivative_comp]
    rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative] at he
    rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_divX,zero_add]
    simpa only [zero_add,Nat.cast_zero,mul_one] using he
  rw [hF] at hD
  have hQ : q.derivative.eval z*u.val.det=-ε*D := by
    have hCol : u.val.col (Sum.inl 0)=(fun i ↦ u.val i (Sum.inl 0)) := rfl
    simpa only [D,hCol,crossoverArcPinnedOutputMatrix,mul_zero,zero_smul,sub_zero,Matrix.one_mul] using hD
  have hRatio : crossoverRingArcCompanionQuotient A (X.submatrix d.symm d.symm) a ε z w/
      q.derivative.eval z=N w/D := by
    have hM : crossoverRingArcCompanionQuotient A (X.submatrix d.symm d.symm) a ε z w*u.val.det=-ε*N w := hN
    rw [← mul_div_mul_right _ _ hU,hM,hQ,mul_div_mul_left _ _ (neg_ne_zero.mpr hε)]
  have hNorm := norm_crossoverArcUnitBorder_eq_complement Y u
  change ‖D‖=‖((schurFlagComplementColumns u)ᴴ*Y*schurFlagComplementColumns u).det‖ at hNorm
  unfold crossoverRingArcOrdinaryCompanionReadout
  dsimp only
  rw [hX,← hNorm]
  change ENNReal.ofReal (‖D‖^2)*(if p.derivative.eval z=0 then 0 else
      ψ z*ENNReal.ofReal (‖Complex.exp (-w*conj (b z))*
        (crossoverRingArcCompanionQuotient A (X.submatrix d.symm d.symm) a ε z w/q.derivative.eval z)‖^2))=_
  rw [hRatio]
  by_cases hp' : p.derivative.eval z=0
  · simp [hp']
  · by_cases hq' : q.derivative.eval z=0
    · have hz : -ε*D=0 := hQ.symm.trans (by rw [hq',zero_mul])
      have hD₀ : D=0 := (mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr hε)
      simp [hp',hq',hD₀]
    · have hD₀ : D≠0 := fun hd ↦ (mul_ne_zero hq' hU) (by simpa only [hd,mul_zero] using hQ)
      simp only [hp',hq',false_or,ite_false]
      rw [mul_left_comm (ENNReal.ofReal _),← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 2
      simp only [norm_mul,norm_div,mul_pow,div_pow]
      field_simp [norm_ne_zero_iff.mpr hD₀]
      rfl

end NHBandPoisson
