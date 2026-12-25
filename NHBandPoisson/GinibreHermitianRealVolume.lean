module

public import NHBandPoisson.GinibreComplexHermitianCoordinates
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! The coordinate box and the Wishart density use the same Lebesgue normalization. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

def ginibreHermitianRealIndex (k : ℕ) :
    (Fin k ⊕ (FlagLowerEntry k ⊕ FlagLowerEntry k)) ≃ Fin k × Fin k where
  toFun
    | .inl i => (i,i)
    | .inr (.inl p) => (p.1,p.2.val)
    | .inr (.inr p) => (p.2.val,p.1)
  invFun p := if he : p.1=p.2 then .inl p.1
    else if h : p.1 < p.2 then .inr (.inl ⟨p.1,p.2,h⟩)
    else .inr (.inr ⟨p.2,p.1,lt_of_le_of_ne (le_of_not_gt h) (Ne.symm he)⟩)
  left_inv
    | .inl i => by simp
    | .inr (.inl p) => by simp [p.2.property,p.2.property.ne]
    | .inr (.inr p) => by simp [p.2.property.ne',not_lt_of_gt p.2.property]
  right_inv := by
    rintro ⟨i,j⟩
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h,h.ne]
    · simp
    · simp [h.ne',not_lt_of_gt h]

variable (k : ℕ)
local notation "F" => Fin k
local notation "P" => FlagLowerEntry k
local notation "X" => F × F → ℝ
local notation "H" => HermitianMatrixCoordinates k

def ginibreHermitianOffDiagonalRealEquiv :
    (P ⊕ P → ℝ) ≃ᵐ (P → ℂ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : P ⊕ P ↦ ℝ)).trans
    ((MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ P).symm.trans
      (MeasurableEquiv.piCongrRight (fun _ : P ↦ Complex.measurableEquivRealProd.symm)))

def ginibreHermitianRealVolumeEquiv : X ≃ᵐ H :=
  (MeasurableEquiv.piCongrLeft (fun _ : F ⊕ (P ⊕ P) ↦ ℝ) (ginibreHermitianRealIndex k).symm).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : F ⊕ (P ⊕ P) ↦ ℝ)).trans
      ((MeasurableEquiv.refl (F → ℝ)).prodCongr (ginibreHermitianOffDiagonalRealEquiv k)))

theorem volume_preserving_ginibreHermitianRealVolumeEquiv :
    MeasurePreserving (ginibreHermitianRealVolumeEquiv k) volume volume := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ P
  have hE : MeasurePreserving e volume volume :=
    volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ P
  have hComplex := volume_preserving_pi (fun _ : P ↦ Complex.volume_preserving_equiv_real_prod.symm)
  have hOff : MeasurePreserving (ginibreHermitianOffDiagonalRealEquiv k) volume volume :=
    hComplex.comp ((hE.symm e).comp (volume_measurePreserving_sumPiEquivProdPi _))
  exact ((MeasurePreserving.id (volume : Measure (F → ℝ))).prod hOff).comp
    ((volume_measurePreserving_sumPiEquivProdPi _).comp
      (volume_measurePreserving_piCongrLeft _ (ginibreHermitianRealIndex k).symm))

theorem ginibreHermitianRealVolumeEquiv_apply (x : X) :
    ginibreHermitianRealVolumeEquiv k x =
      (fun i ↦ x (i,i),fun p ↦ (x (p.1,p.2.val):ℂ)+Complex.I*(x (p.2.val,p.1):ℂ)) := by
  let e := ginibreHermitianRealIndex k
  let y := MeasurableEquiv.piCongrLeft (fun _ : F ⊕ (P ⊕ P) ↦ ℝ) e.symm x
  have hy (a : F ⊕ (P ⊕ P)) : y a = x (e a) := by
    have h := MeasurableEquiv.piCongrLeft_apply_apply e.symm
      (β := fun _ : F ⊕ (P ⊕ P) ↦ ℝ) x (e a)
    simpa only [Equiv.symm_apply_apply,y] using h
  apply Prod.ext
  · funext i
    exact hy (.inl i)
  · funext p
    change Complex.measurableEquivRealProd.symm (y (.inr (.inl p)),y (.inr (.inr p))) = _
    rw [hy,hy]
    change Complex.measurableEquivRealProd.symm (x (p.1,p.2.val),x (p.2.val,p.1)) = _
    rw [Complex.measurableEquivRealProd_symm_apply]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

theorem ginibreHermitianRealCoordinates_eq_realVolumeEquiv (x : X) :
    ginibreHermitianRealCoordinates x =
      hermitianMatrixOfCoordinates (ginibreHermitianRealVolumeEquiv k x) := by
  rw [ginibreHermitianRealVolumeEquiv_apply]
  rfl

end NHBandPoisson
