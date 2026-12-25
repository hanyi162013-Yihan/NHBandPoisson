module

public import NHBandPoisson.JointProjectedDetFibre
public import NHBandPoisson.JointProjectiveMark

/-! The Gaussian fibre, spectral mark, and full constraint volume
are independent of the phases representing the two unit lines. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators ComplexConjugate ENNReal

namespace NHBandPoisson

variable {n : ℕ}

theorem jointConstraintProjection_smul (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j,JointScalarPivot i j → S i j) (l r : Fin (n+1) → ℂ)
    (hl : ∀ i,l i≠0) (hr : ∀ i,r i≠0) {a b : ℂ} (ha : a≠0) (hb : b≠0) :
    kernelCoordinateProjection (jointConstraintGraphMatrix S hS (a • l) (b • r))=
      kernelCoordinateProjection (jointConstraintGraphMatrix S hS l r) := by
  apply kernelCoordinateProjection_eq_of_same_range _ _ (jointConstraintGraph_gram_det_ne_zero S hS _ _)
    (jointConstraintGraph_gram_det_ne_zero S hS _ _)
  intro y
  have hLa (i : Fin (n+1)) : (a • l) i≠0 := mul_ne_zero ha (hl i)
  have hRb (i : Fin (n+1)) : (b • r) i≠0 := mul_ne_zero hb (hr i)
  rw [jointConstraintGraph_range S hS (a • l) (b • r) hLa hRb y,
    jointConstraintGraph_range S hS l r hl hr y,Matrix.mulVec_smul,Matrix.smul_vecMul,
    smul_eq_zero,smul_eq_zero,or_iff_right hb,or_iff_right ha]

theorem normalizedGaussianDirection_apply_ne_zero {I : Type*} [Fintype I]
    (v : I → ℂ) (i : I) (h : v i≠0) : normalizedGaussianDirection v i≠0 := by
  have hv : v≠0 := fun hz ↦ h (congrFun hz i)
  intro hz
  have hScale := congrFun (sqrt_directionLengthSq_smul_normalizedGaussianDirection v hv) i
  rw [Pi.smul_apply,hz,smul_zero] at hScale
  exact h hScale.symm

theorem jointConstraintProjection_normalized (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j,JointScalarPivot i j → S i j) (l r : Fin (n+1) → ℂ)
    (hl : ∀ i,l i≠0) (hr : ∀ i,r i≠0) :
    kernelCoordinateProjection (jointConstraintGraphMatrix S hS (normalizedGaussianDirection l) (normalizedGaussianDirection r))=
      kernelCoordinateProjection (jointConstraintGraphMatrix S hS l r) := by
  let L := normalizedGaussianDirection l
  let R := normalizedGaussianDirection r
  have hLn : ∀ i,L i≠0 := fun i ↦ normalizedGaussianDirection_apply_ne_zero l i (hl i)
  have hRn : ∀ i,R i≠0 := fun i ↦ normalizedGaussianDirection_apply_ne_zero r i (hr i)
  have hL : l≠0 := fun h ↦ hl (Fin.last n) (congrFun h _)
  have hR : r≠0 := fun h ↦ hr (Fin.last n) (congrFun h _)
  have ha : (Real.sqrt (directionLengthSq l):ℂ)≠0 := by
    intro hz
    apply hL
    rw [← sqrt_directionLengthSq_smul_normalizedGaussianDirection l hL,hz,zero_smul]
  have hb : (Real.sqrt (directionLengthSq r):ℂ)≠0 := by
    intro hz
    apply hR
    rw [← sqrt_directionLengthSq_smul_normalizedGaussianDirection r hR,hz,zero_smul]
  have h := jointConstraintProjection_smul S hS L R hLn hRn ha hb
  change kernelCoordinateProjection (jointConstraintGraphMatrix S hS
      ((Real.sqrt (directionLengthSq l):ℂ) • normalizedGaussianDirection l)
      ((Real.sqrt (directionLengthSq r):ℂ) • normalizedGaussianDirection r))=_ at h
  rw [sqrt_directionLengthSq_smul_normalizedGaussianDirection l hL,
    sqrt_directionLengthSq_smul_normalizedGaussianDirection r hR] at h
  exact h.symm

theorem jointAugmentedDetWeight_unit_smul (Y : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hY : Y.det=0) (l r : Fin (n+1) → ℂ) {a b : ℂ} (ha : ‖a‖=1) (hb : ‖b‖=1) :
    jointAugmentedDetWeight Y (a • l) (b • r)=jointAugmentedDetWeight Y l r := by
  have hL : (fun i ↦ conj ((a • l) i))=conj a • (fun i ↦ conj (l i)) := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,map_mul]
  have hR : (fun i ↦ conj ((b • r) i))=conj b • (fun i ↦ conj (r i)) := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,map_mul]
  unfold jointAugmentedDetWeight
  rw [hL,hR,det_add_vecMulVec_eq_adjugate,det_add_vecMulVec_eq_adjugate,hY,zero_add,zero_add,
    Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul,norm_mul,Complex.norm_conj,ha,hb,one_mul]

theorem jointNormalizedConstraintVolume_unit_smul (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (l r : Fin (n+1) → ℂ) {a b : ℂ} (ha : ‖a‖=1) (hb : ‖b‖=1) :
    jointNormalizedConstraintVolume S (a • l) (b • r)=jointNormalizedConstraintVolume S l r := by
  let D : Matrix (JointFullActionIndex n) (JointFullActionIndex n) ℂ :=
    Matrix.diagonal (Sum.elim (fun _ ↦ b) (fun _ ↦ a))
  have hC : jointFullConstraintMatrix S (a • l) (b • r)=D*jointFullConstraintMatrix S l r := by
    ext i p
    rw [Matrix.diagonal_mul]
    rcases i with i | i <;> simp [D,jointFullConstraintMatrix,mul_ite]
  have hD : Dᴴ*D=1 := by
    unfold D
    rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    congr 1
    funext i
    have g (x : ℂ) (hx : ‖x‖=1) : conj x*x=1 := by
      rw [mul_comm,Complex.mul_conj',hx,Complex.ofReal_one,one_pow]
    rcases i with i | i
    · exact g b hb
    · exact g a ha
  unfold jointNormalizedConstraintVolume jointFullConstraintGram
  rw [hC,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (jointFullConstraintMatrix S l r),
    ← Matrix.mul_assoc D,trace_adjugate_unitary_conjugation _ D hD]

theorem jointProjectedDetFibre_unit_smul (W : ℕ) (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j,JointScalarPivot i j → S i j) (z : ℂ) (l r : Fin (n+1) → ℂ)
    (hl : ∀ i,l i≠0) (hr : ∀ i,r i≠0) {a b : ℂ} (ha : ‖a‖=1) (hb : ‖b‖=1) :
    jointProjectedDetFibre W S hS z (a • l) (b • r)=jointProjectedDetFibre W S hS z l r := by
  have hA : a≠0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
  have hB : b≠0 := norm_ne_zero_iff.mp (by rw [hb]; exact one_ne_zero)
  unfold jointProjectedDetFibre
  simp only [jointConstraintProjection_smul S hS l r hl hr hA hB]
  congr 1
  apply lintegral_congr
  intro x
  let B := jointConstraintGraphMatrix S hS l r
  let s := jointSpectralDiagonalEntries S z
  let y := kernelCoordinateProjection B*ᵥ(x-s)
  let Y := jointMatrixOfEntries S y
  have hr₀ : r≠0 := fun h ↦ hr (Fin.last n) (congrFun h _)
  have hY : Y*ᵥr=0 :=
    ((jointConstraintGraph_range S hS l r hl hr y).mp (kernelCoordinateProjection_mem B (x-s))).1
  have hDet : Y.det=0 := by
    by_contra h
    have hU := (Matrix.isUnit_iff_isUnit_det Y).mpr (isUnit_iff_ne_zero.mpr h)
    exact hr₀ ((Matrix.mulVec_injective_iff_isUnit.mpr hU) (hY.trans (Matrix.mulVec_zero _).symm))
  exact congrArg ENNReal.ofReal (jointAugmentedDetWeight_unit_smul Y hDet l r ha hb)

end NHBandPoisson
