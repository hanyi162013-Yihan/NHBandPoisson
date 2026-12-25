module

public import NHBandPoisson.GinibreFrameRowMeanShift

/-! The closed free-row shear shift has a finite-rank Jacobian with an exact terminal factor. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped ENNReal

namespace NHBandPoisson

private theorem det_id_sub_comp_comm {R V W : Type*} [Field R]
    [AddCommGroup V] [Module R V] [FiniteDimensional R V]
    [AddCommGroup W] [Module R W] [FiniteDimensional R W]
    (a : V →ₗ[R] W) (b : W →ₗ[R] V) :
    (LinearMap.id-b.comp a).det=(LinearMap.id-a.comp b).det := by
  classical
  let I := Module.Free.ChooseBasisIndex R V
  let J := Module.Free.ChooseBasisIndex R W
  let u : Module.Basis I R V := Module.Free.chooseBasis R V
  let v : Module.Basis J R W := Module.Free.chooseBasis R W
  let _ : Fintype I := Fintype.ofFinite I
  let _ : Fintype J := Fintype.ofFinite J
  let A := LinearMap.toMatrix u v a
  let B := LinearMap.toMatrix v u b
  calc
    _ = (1-B*A).det := by
      rw [← LinearMap.det_toMatrix u,map_sub,LinearMap.toMatrix_id,LinearMap.toMatrix_comp u v u]
    _ = (1-A*B).det := Matrix.det_one_sub_mul_comm B A
    _ = _ := by
      rw [← LinearMap.det_toMatrix v,map_sub,LinearMap.toMatrix_id,LinearMap.toMatrix_comp v u v]

variable {k n : ℕ}
local notation "I" => Fin k
local notation "V" => (I → ℂ)
local notation "M" => Matrix I I ℂ
local notation "J" => Fin (n+1)
local notation "X" => (Fin n → V)

def ginibreFrameRowWeightDifference (E : J → M) : X →ₗ[ℂ] V where
  toFun x := ∑ i : Fin n, x i ᵥ* (E i.castSucc-E (Fin.last n))
  map_add' x y := by
    simp only [Pi.add_apply,add_vecMul,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,smul_vecMul,Finset.smul_sum,RingHom.id_apply]

def ginibreFrameRowConstantCorrection (E : J → M) : V →ₗ[ℂ] X where
  toFun v _ := v ᵥ* (∑ i, E i)⁻¹
  map_add' x y := by ext i j; simp only [add_vecMul,Pi.add_apply]
  map_smul' a x := by ext i j; simp only [smul_vecMul,Pi.smul_apply,RingHom.id_apply]

def ginibreFrameFreeRowShift (E : J → M) : X →ₗ[ℂ] X :=
  LinearMap.id-(ginibreFrameRowConstantCorrection E).comp (ginibreFrameRowWeightDifference E)

theorem ginibreFrameFreeRowShift_apply (E : J → M) (x : X) (i : Fin n) :
    ginibreFrameFreeRowShift E x i =
      x i+ginibreFrameRowMeanShift E (Fin.snoc (α:=fun _ ↦ V) x (-∑ j, x j)) := by
  have hSum : (∑ j, (Fin.snoc (α:=fun _ ↦ V) x (-∑ i, x i)) j ᵥ* E j)=
      ∑ i : Fin n, x i ᵥ* (E i.castSucc-E (Fin.last n)) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc,Fin.snoc_last,neg_vecMul,vecMul_sub,Finset.sum_sub_distrib,sum_vecMul]
    rw [sub_eq_add_neg]
  change x i-(∑ j : Fin n, x j ᵥ* (E j.castSucc-E (Fin.last n))) ᵥ* (∑ i, E i)⁻¹ = _
  rw [ginibreFrameRowMeanShift,hSum,neg_vecMul,sub_eq_add_neg]

theorem det_ginibreFrameFreeRowShift (E : J → M) (hE : IsUnit (∑ i, E i).det) :
    (ginibreFrameFreeRowShift E).det =
      (((n+1:ℂ) • ((∑ i, E i)⁻¹*E (Fin.last n))):M).det := by
  let A := ginibreFrameRowWeightDifference E
  let B := ginibreFrameRowConstantCorrection E
  let D := ∑ i, E i
  let c : ℂ := (n:ℂ)+1
  let Q : M := c • (D⁻¹*E (Fin.last n))
  have hSum : (∑ i : Fin n, (E i.castSucc-E (Fin.last n)))=D-c • E (Fin.last n) := by
    unfold D c
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fin.sum_univ_castSucc]
    simp only [Nat.cast_smul_eq_nsmul,add_smul,one_smul]
    abel
  have hF : LinearMap.id-A.comp B=Qᵀ.toLin' := by
    apply LinearMap.ext
    intro v
    rw [Matrix.toLin'_apply,Matrix.mulVec_transpose]
    change v-(∑ i : Fin n, (v ᵥ* D⁻¹) ᵥ* (E i.castSucc-E (Fin.last n)))=v ᵥ* Q
    rw [← vecMul_sum,hSum,vecMul_sub,vecMul_vecMul,Matrix.nonsing_inv_mul D hE,vecMul_one,
      sub_sub_cancel,vecMul_vecMul]
    simp [Q]
  change (LinearMap.id-B.comp A).det=Q.det
  rw [det_id_sub_comp_comm,hF,LinearMap.det_toLin',Matrix.det_transpose]

theorem det_real_ginibreFrameFreeRowShift (E : J → M) (hE : IsUnit (∑ i, E i).det) :
    ((ginibreFrameFreeRowShift E).restrictScalars ℝ).det =
      Complex.normSq ((((n+1:ℂ) • ((∑ i, E i)⁻¹*E (Fin.last n))):M).det) := by
  rw [LinearMap.det_restrictScalars,det_ginibreFrameFreeRowShift E hE,Algebra.norm_complex_eq]
  rfl

end NHBandPoisson
