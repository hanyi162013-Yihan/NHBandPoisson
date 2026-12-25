module

public import NHBandPoisson.GinibreFrameHaarPath
public import NHBandPoisson.GinibreFrameRemainderSum
public import NHBandPoisson.GinibreFrameTriangularCoordinates
public import NHBandPoisson.SchurFlagConeAnchor

/-! Free triangular increments determine all anchored vertices and the final closing increment. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => Mˣ
local notation "X" => HermitianMatrixCoordinates k

def ginibreFrameTriangularUnit (x : X) : U := (isUnit_ginibreFrameTriangular x).unit

@[simp] theorem ginibreFrameTriangularUnit_val (x : X) :
    (ginibreFrameTriangularUnit x).val=ginibreFrameTriangular x :=
  (isUnit_ginibreFrameTriangular x).unit_spec

def ginibreFrameUnitPath : (n : ℕ) → U → (Fin n → X) → Fin (n+1) → U
  | 0, H, _ => fun _ ↦ H
  | n+1, H, x =>
      Fin.cons H (ginibreFrameUnitPath n (H*ginibreFrameTriangularUnit (x 0)) (Fin.tail x))

@[simp] theorem ginibreFrameUnitPath_zero (n : ℕ) (H : U) (x : Fin n → X) :
    ginibreFrameUnitPath n H x 0=H := by
  cases n <;> rfl

theorem ginibreFrameUnitPath_succ (n : ℕ) (H : U) (x : Fin n → X) (i : Fin n) :
    ginibreFrameUnitPath n H x i.succ =
      ginibreFrameUnitPath n H x i.castSucc*ginibreFrameTriangularUnit (x i) := by
  induction n generalizing H with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [ginibreFrameUnitPath]
    · have hj : j.succ.castSucc=j.castSucc.succ := Fin.ext rfl
      rw [hj]
      exact ih (H*ginibreFrameTriangularUnit (x 0)) (Fin.tail x) j

theorem ginibreFrameHaarPath_eq_unitPath (n : ℕ) (H : U) (x : Fin n → X) (i : Fin n) :
    ginibreFrameHaarPath n H.val x i =
      hermitianMatrixReadout (frameMassGram (ginibreFrameUnitPath n H x i.succ)) := by
  induction n generalizing H with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [ginibreFrameHaarPath,ginibreFrameUnitPath,frameMassGram]
    · simpa only [ginibreFrameHaarPath,ginibreFrameUnitPath,Fin.cons_succ,Units.val_mul,
        ginibreFrameTriangularUnit_val] using ih (H*ginibreFrameTriangularUnit (x 0)) (Fin.tail x) j

theorem ginibreFrameUnitPath_triangular_pos (n : ℕ) (H : U) (x : Fin n → X)
    (hH : H.val.IsLowerTriangular) (hp : ∀ j, 0<H.val j j) (i : Fin (n+1)) :
    (ginibreFrameUnitPath n H x i).val.IsLowerTriangular ∧
      ∀ j, 0<(ginibreFrameUnitPath n H x i).val j j := by
  induction n generalizing H with
  | zero => exact ⟨hH,hp⟩
  | succ n ih =>
    refine Fin.cases ⟨hH,hp⟩ (fun j ↦ ?_) i
    have hA := ginibreFrameTriangular_lower (x 0)
    have hP (b : Fin k) : 0<ginibreFrameTriangular (x 0) b b := by
      rw [ginibreFrameTriangular_diag]
      exact Complex.pos_iff.mpr ⟨Real.exp_pos _,rfl⟩
    have hMul (b : Fin k) : 0<(H.val*ginibreFrameTriangular (x 0)) b b := by
      rw [ginibreLowerTriangular_mul_diag _ _ hH hA]
      exact mul_pos (hp b) (hP b)
    have hLower : (H*ginibreFrameTriangularUnit (x 0)).val.IsLowerTriangular := by
      simpa only [Units.val_mul,ginibreFrameTriangularUnit_val] using hH.mul hA
    have hPos (b : Fin k) : 0<(H*ginibreFrameTriangularUnit (x 0)).val b b := by
      simpa only [Units.val_mul,ginibreFrameTriangularUnit_val] using hMul b
    exact ih (H*ginibreFrameTriangularUnit (x 0)) (Fin.tail x) hLower hPos j

theorem ginibreFrameUnitPath_last_eq_ordered_product (n : ℕ) (H : U) (x : Fin n → X) :
    ginibreFrameUnitPath n H x (Fin.last n)=
      H*(List.ofFn (fun i ↦ ginibreFrameTriangularUnit (x i))).prod := by
  induction n generalizing H with
  | zero => simp [ginibreFrameUnitPath,List.ofFn_zero]
  | succ n ih =>
    rw [show Fin.last (n+1)=(Fin.last n).succ by rfl,ginibreFrameUnitPath,Fin.cons_succ,ih,
      List.ofFn_succ,List.prod_cons,mul_assoc]
    rfl

def ginibreFrameCloseCoordinates {n : ℕ} (x : Fin n → X) : Fin (n+1) → X :=
  Fin.snoc x (ginibreFrameCoordinatesOfTriangular ((ginibreFrameUnitPath n 1 x (Fin.last n))⁻¹).val)

theorem ginibreFrameCloseCoordinates_increment {n : ℕ} (x : Fin n → X) (i : Fin (n+1)) :
    (frameMassIncrement (finRotate (n+1)) (ginibreFrameUnitPath n 1 x) i).val =
      ginibreFrameTriangular (ginibreFrameCloseCoordinates x i) := by
  let H := ginibreFrameUnitPath n 1 x
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [ginibreFrameCloseCoordinates,Fin.snoc_last,frameMassIncrement,finRotate_last,
      ginibreFrameUnitPath_zero,mul_one]
    let u := H (Fin.last n)
    obtain ⟨hT,hD⟩ := ginibreFrameUnitPath_triangular_pos n 1 x Matrix.blockTriangular_one
      (fun _ ↦ by simp) (Fin.last n)
    have hU : IsUnit u.val.det := (Matrix.isUnit_iff_isUnit_det _).mp u.isUnit
    have hInv : (u⁻¹:U).val=u.val⁻¹ := by
      exact (Matrix.inv_eq_left_inv (by simp : (u⁻¹:U).val*u.val=1)).symm
    have hTI := Matrix.blockTriangular_inv_of_blockTriangular hT
    have hDI (j : Fin k) : 0<u.val⁻¹ j j := by
      have h := ginibreLowerTriangular_mul_diag u.val u.val⁻¹ hT hTI j
      rw [Matrix.mul_nonsing_inv _ hU,Matrix.one_apply_eq] at h
      have hR : u.val⁻¹ j j=(u.val j j)⁻¹ := (eq_inv_of_mul_eq_one_right h.symm)
      rw [hR]
      exact inv_pos.mpr (hD j)
    rw [hInv,ginibreFrameTriangular_coordinates _ hTI hDI]
  · have hNext : finRotate (n+1) j.castSucc=j.succ := finRotate_of_lt j.isLt
    rw [ginibreFrameCloseCoordinates,Fin.snoc_castSucc,frameMassIncrement,hNext,
      ginibreFrameUnitPath_succ,← mul_assoc,inv_mul_cancel,one_mul,ginibreFrameTriangularUnit_val]

theorem anchoredConeField_ginibreFrameHaarPath {n : ℕ} (x : Fin n → X) :
    anchoredConeField (ginibreFrameHaarPath n 1 x)=frameMassGram ∘ ginibreFrameUnitPath n 1 x := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [anchoredConeField,frameMassGram]
  · have h := ginibreFrameHaarPath_eq_unitPath n (1:U) x j
    change ginibreFrameHaarPath n (1:M) x j =
      hermitianMatrixReadout (frameMassGram (ginibreFrameUnitPath n 1 x j.succ)) at h
    rw [anchoredConeField,Fin.cons_succ,h]
    let A := frameMassGram (ginibreFrameUnitPath n 1 x j.succ)
    change hermitianMatrixOfCoordinates (hermitianMatrixReadout A)=A
    exact hermitianMatrixOfCoordinates_readout A
      (frameMassGram_posDef (ginibreFrameUnitPath n 1 x j.succ)).isHermitian


theorem ginibreFrameCloseCoordinates_product_eq_one {n : ℕ} (x : Fin n → X) :
    (List.ofFn (fun i ↦ ginibreFrameTriangularUnit (ginibreFrameCloseCoordinates x i))).prod=1 := by
  let H := ginibreFrameUnitPath n 1 x
  let g (i : Fin (n+1)) := ginibreFrameTriangularUnit (ginibreFrameCloseCoordinates x i)
  have hFree (i : Fin n) : g i.castSucc=ginibreFrameTriangularUnit (x i) := by
    unfold g ginibreFrameCloseCoordinates
    rw [Fin.snoc_castSucc]
  have hLast : g (Fin.last n)=(H (Fin.last n))⁻¹ := by
    apply Units.ext
    have h := ginibreFrameCloseCoordinates_increment x (Fin.last n)
    rw [frameMassIncrement,finRotate_last,ginibreFrameUnitPath_zero,mul_one] at h
    simpa only [g,ginibreFrameTriangularUnit_val] using h.symm
  change (List.ofFn g).prod=1
  rw [List.ofFn_succ',List.prod_concat,funext hFree,hLast,
    show (List.ofFn (fun i ↦ ginibreFrameTriangularUnit (x i))).prod=H (Fin.last n) by
      unfold H
      rw [ginibreFrameUnitPath_last_eq_ordered_product,one_mul],
    mul_inv_cancel]

theorem ginibreFrameCloseCoordinates_diag_sum_zero {n : ℕ} (x : Fin n → X) (j : Fin k) :
    (∑ i, (ginibreFrameCloseCoordinates x i).1 j)=0 := by
  let g (i : Fin (n+1)) := ginibreFrameTriangularUnit (ginibreFrameCloseCoordinates x i)
  let a (i : Fin (n+1)) (b : Fin k) := (ginibreFrameCloseCoordinates x i).1 b/2
  have hT (i : Fin (n+1)) : (g i).val.IsLowerTriangular := by
    dsimp only [g]
    rw [ginibreFrameTriangularUnit_val]
    exact ginibreFrameTriangular_lower _
  have hD (i : Fin (n+1)) (b : Fin k) : (g i).val b b=(Real.exp (a i b):ℂ) := by
    simp only [g,ginibreFrameTriangularUnit_val,ginibreFrameTriangular_diag,a]
  have h := (ginibreLowerTriangular_ordered_prod g a hT hD).2 j
  have hg : (List.ofFn g).prod=1 := ginibreFrameCloseCoordinates_product_eq_one x
  rw [hg,Units.val_one,Matrix.one_apply_eq] at h
  have he := congrArg Complex.re h
  simp only [Complex.one_re,Complex.ofReal_re] at he
  have hZero : (∑ i, a i j)=0 := Real.exp_injective (he.symm.trans Real.exp_zero.symm)
  change (∑ i, (ginibreFrameCloseCoordinates x i).1 j/2)=0 at hZero
  rw [← Finset.sum_div,div_eq_zero_iff] at hZero
  exact hZero.resolve_right (by norm_num)

theorem sum_ginibreFrameHaarLogDensity_closed {n : ℕ} (x : Fin n → X) :
    (∑ i, ginibreFrameHaarLogDensity (ginibreFrameCloseCoordinates x i))=0 := by
  unfold ginibreFrameHaarLogDensity
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,ginibreFrameCloseCoordinates_diag_sum_zero,mul_zero,Finset.sum_const_zero]

end NHBandPoisson
