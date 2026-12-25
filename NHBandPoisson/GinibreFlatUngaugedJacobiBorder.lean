module

public import NHBandPoisson.GinibreJacobiPairedGauge
public import NHBandPoisson.GinibreConstantNormalAction

/-! The flat Jacobi determinant keeps the same scalar value for every
constant unitary height in the original ungauged operator. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "X" => F×F
local notation "I" => J×X
local notation "A" => (X×Fin l)⊕X
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F

set_option maxHeartbeats 5500000 in
theorem det_ginibreFlatUngaugedCycleJacobiBorder (a : ℂ) {δ : ℝ} (hδ : 0<δ) (ha : δ≤1-‖a‖^2)
    (u : U) :
    let e := ginibreCycleModeToRingIndex l X
    let ee := Equiv.sumCongr e e
    let T₀ := (ginibreRingUngaugedAugmented (fun _ : J ↦ (1:M)) (fun _ ↦ 1)
      (fun _ ↦ ((1-‖a‖^2:ℝ):ℂ) • (1:M)) (fun _ ↦ u) a).submatrix ee ee
    let W := ginibreCycleFlatPairedNormals l X
    (Wᴴ*T₀⁻¹*W).det=((3/2:ℂ)*(((1-‖a‖^2:ℝ):ℂ)⁻¹))^(Fintype.card X) := by
  intro e ee T₀ W
  let u₀ (_ : J) := u
  let g₀ (_ : J) : M := 1
  let R₀ (_ : J) : M := ((1-‖a‖^2:ℝ):ℂ) • (1:M)
  let V := ginibreRingSiteFlavorUnitary u₀
  let Z := V.val.submatrix e e
  let C := (1:M) ⊗ₖ u.val
  let P := Matrix.fromBlocks (1:Matrix A A ℂ) 0 0 Z
  let Q := Matrix.fromBlocks Zᴴ 0 0 (1:Matrix A A ℂ)
  let p := Matrix.fromBlocks (1:Matrix X X ℂ) 0 0 C
  let q := Matrix.fromBlocks C 0 0 (1:Matrix X X ℂ)
  have hZ : Zᴴ*Z=1 := by
    unfold Z
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,complexUnitary_conjTranspose_mul,
      Matrix.submatrix_one_equiv]
  have hZd : IsUnit Z.det := by
    have h := congrArg Matrix.det hZ
    rw [Matrix.det_mul,Matrix.det_one] at h
    exact isUnit_iff_ne_zero.mpr (fun hz ↦ by rw [hz,mul_zero] at h; exact zero_ne_one h)
  have hP : IsUnit P.det := by
    unfold P
    rwa [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul]
  have hQ : IsUnit Q.det := by
    unfold Q
    rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one,Matrix.det_conjTranspose]
    exact hZd.star
  have hCv : Cᴴ*C=1 := by
    unfold C
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      Matrix.one_mul,complexUnitary_conjTranspose_mul,Matrix.one_kronecker_one]
  have hDp : star q.det*p.det=1 := by
    have h := congrArg Matrix.det hCv
    rw [Matrix.det_mul,Matrix.det_conjTranspose,Matrix.det_one] at h
    simpa only [p,q,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,mul_one] using h
  let v : Matrix A X ℂ := ginibreCycleNormalColumns l
  have hV : Z*v=v*C := ginibreRingConstantFlavorUnitary_mul_cycleNormal u
  have hPW : P*W=W*p := by
    simp only [P,W,p,ginibreCycleFlatPairedNormals,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
      Matrix.one_mul,Matrix.mul_one,zero_add,add_zero,show Z*ginibreCycleNormalColumns l=_ from hV]
    rfl
  have hQW : Qᴴ*W=W*q := by
    simp only [Q,W,q,ginibreCycleFlatPairedNormals,Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_one,
      Matrix.conjTranspose_zero,Matrix.conjTranspose_conjTranspose,Matrix.fromBlocks_multiply,
      Matrix.mul_zero,Matrix.zero_mul,Matrix.one_mul,Matrix.mul_one,zero_add,add_zero,
      show Z*ginibreCycleNormalColumns l=_ from hV]
    rfl
  have hCal : ginibreRingGaugedAugmented g₀ g₀ R₀ u₀ a=ginibreRingGaugedAugmentedFlat l k a := by
    let f := ginibreRingAugmentedTensorEquiv l k
    have hm : (ginibreRingGaugedAugmented g₀ g₀ R₀ u₀ a).submatrix f f=
        (ginibreRingGaugedAugmentedFlat l k a).submatrix f f :=
      (ginibreRingGaugedAugmented_flat a u).trans (ginibreRingGaugedAugmented_flat a (1:U)).symm
    ext i j
    have hd := congrArg (fun B : Matrix _ _ ℂ ↦ B (f.symm i) (f.symm j)) hm
    simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply] using hd
  let L₀ := Matrix.fromBlocks (1:Matrix I I ℂ) 0 0 V.val
  let Q₀ := Matrix.fromBlocks V.valᴴ 0 0 (1:Matrix I I ℂ)
  let Tu := ginibreRingUngaugedAugmented g₀ g₀ R₀ u₀ a
  have hG : ginibreRingGaugedAugmentedFlat l k a=L₀*Tu*Q₀ := by
    rw [← hCal,ginibreRingGaugedAugmented_eq,ginibreGaugedAugmentedOperator_eq]
    rfl
  have hLP : L₀.submatrix ee ee=P := by
    have hOne : (1:Matrix I I ℂ).submatrix e e=1 := Matrix.submatrix_one_equiv e
    ext (i|i) (j|j) <;> simp [P,L₀,ee,Matrix.submatrix_apply,Z] <;>
      exact congrArg (fun B : Matrix A A ℂ ↦ B i j) hOne
  have hQQ : Q₀.submatrix ee ee=Q := by
    have hOne : (1:Matrix I I ℂ).submatrix e e=1 := Matrix.submatrix_one_equiv e
    ext (i|i) (j|j) <;> simp [Q,Q₀,ee,Matrix.submatrix_apply,Z,Matrix.conjTranspose_apply] <;>
      exact congrArg (fun B : Matrix A A ℂ ↦ B i j) hOne
  have hMode : (ginibreRingGaugedAugmentedFlat l k a).submatrix ee ee=P*T₀*Q := by
    rw [hG,← Matrix.submatrix_mul_equiv (L₀*Tu) Q₀ ee ee ee,
      ← Matrix.submatrix_mul_equiv L₀ Tu ee ee ee,hLP,hQQ]
  rw [det_ginibreJacobiBorder_eq_of_paired_gauge T₀ P Q W p q hP hQ hPW hQW hDp,← hMode]
  exact det_ginibreFlatCycleJacobiBorder a hδ ha

end NHBandPoisson
