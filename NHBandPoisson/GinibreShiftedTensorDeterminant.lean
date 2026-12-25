module

public import NHBandPoisson.GinibreShiftedTensorTerms
public import NHBandPoisson.GinibrePeriodicDeterminantExpansion
public import NHBandPoisson.GinibreCompressionReindex
public import NHBandPoisson.GinibreL2InversePerturbation

/-! A finite collection of nearest-neighbor tensor terms gives a single
log-determinant expansion, with the sum of their contracted linear terms. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker BigOperators Fin.CommRing

namespace NHBandPoisson

variable {l : ℕ} {F H A : Type*} [Fintype F] [DecidableEq F] [Fintype H] [DecidableEq H] [Fintype A]
local notation "J" => Fin (l+1)
local notation "X" => F × H
local notation "I" => (J⊕J) × X
local notation "Q" => Matrix I I ℂ
local notation "P" => Matrix X X ℂ
local notation "Term" => GinibreShiftedTensorTerm l F H

def ginibreSpatialSiteEdgeEquiv (l : ℕ) (Y : Type*) :
    Fin (l+1) × (Bool × Y) ≃ ((Fin (l+1) ⊕ Fin (l+1)) × Y) where
  toFun i := (ginibreSiteEdgeLabel i.2.1 i.1,i.2.2)
  invFun j := j.1.elim (fun i ↦ (i,true,j.2)) (fun i ↦ (i,false,j.2))
  left_inv := by rintro ⟨i,b,e⟩; cases b <;> rfl
  right_inv := by rintro ⟨i|i,e⟩ <;> rfl

theorem cyclicBlockDistance_add_le_one {d : J} (hd : d=0 ∨ d=1 ∨ d=-1) (i : J) :
    cyclicBlockDistance i (i+d)≤1 := by
  obtain rfl|rfl|rfl := hd
  · rw [add_zero,cyclicBlockDistance_self]
    omega
  · simpa only [finRotate_apply] using cyclicBlockDistance_finRotate_le i
  · let j : J := i+(-1)
    have hj : finRotate (l+1) j=i := by rw [finRotate_apply]; simp [j,add_assoc]
    change cyclicBlockDistance i j≤1
    rw [cyclicBlockDistance_comm,← hj]
    exact cyclicBlockDistance_finRotate_le j

omit [DecidableEq F] [DecidableEq H] in
private theorem ginibre_trace_submatrix_siteEdge (B : Q) :
    let e := ginibreSpatialSiteEdgeEquiv l X
    (B.submatrix e e).trace=B.trace := by
  intro e
  unfold Matrix.trace
  exact Equiv.sum_comp e (fun i ↦ B i i)

set_option maxHeartbeats 5600000 in
theorem exists_ginibreShiftedTensorDeterminantExpansion_and_inverse [Nonempty F] [Nonempty H]
    (t : A → Term) (a : ℂ)
    (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det)
    (hOffset : ∀ c, (t c).offset=0 ∨ (t c).offset=1 ∨ (t c).offset=-1)
    (r : J → ℝ) {r₀ K : ℝ} (hr : ∀ i, 0≤r i) (hr₀ : 0≤r₀) (hr₁ : r₀≤1) (hBound : ∀ i, r i≤r₀)
    (C D : A → ℝ)
    (hX : ∀ c i, GinibreAffineMatrixControl (r i) (C c) ((t c).left i) (t c).flatLeft ((t c).linearLeft i))
    (hY : ∀ c i, GinibreAffineMatrixControl (r i) (D c) ((t c).right i) (t c).flatRight ((t c).linearRight i))
    (hInv : ‖(ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹‖≤K) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) a
    let B₀ := G ⊗ₖ (1:P)
    let B₁ : Q := ∑ c, (t c).linear
    let B : Q := ∑ c, (t c).actual
    let S := ∑ c, ‖(t c).scalar‖*
      (2*(C c)*‖(t c).flatRight‖+2*‖(t c).flatLeft‖*(D c)+4*(C c)*(D c))
    let w : ℝ := Fintype.card (Bool × X)
    (∑ c, (t c).flat)=B₀ →
    K*(3*w*(S*r₀))≤1/2 →
    ‖B-B₀‖≤(3*w*S)*Real.sqrt (∑ i, (r i)^2) ∧
    (IsUnit B.det ∧ ‖B⁻¹‖≤2*K) ∧
    ∃ z : ℂ, B.det=B₀.det*Complex.exp z ∧
      ‖z-(B₀⁻¹*B₁).trace‖≤3*w^2*(K*S+2*K^2*S^2)*(∑ i, (r i)^2) := by
  intro G B₀ B₁ B S w hFlat hSmall
  let e := ginibreSpatialSiteEdgeEquiv l X
  let B₂ := B-B₀-B₁
  let E := B₁+B₂
  let b c := ‖(t c).scalar‖*(2*C c*‖(t c).flatRight‖+2*‖(t c).flatLeft‖*D c+4*C c*D c)
  have hb (c : A) : 0≤b c := by
    have hC := (hX c 0).constant_nonneg
    have hD := (hY c 0).constant_nonneg
    unfold b
    positivity
  have hS : 0≤S := Finset.sum_nonneg fun c _ ↦ hb c
  have hEq : E=B-B₀ := by unfold E B₂; abel
  have hDiff : B-B₀=∑ c, ((t c).actual-(t c).flat) := by
    rw [Finset.sum_sub_distrib,hFlat]
  have hRem : B₂=∑ c, ((t c).actual-(t c).flat-(t c).linear) := by
    rw [Finset.sum_sub_distrib,← hDiff]
  have hBanded (i j : J × (Bool × X)) (h : 1<cyclicBlockDistance i.1 j.1) :
      E (e i) (e j)=0 ∧ B₂ (e i) (e j)=0 := by
    rcases i with ⟨i,s,x⟩
    rcases j with ⟨j,u,y⟩
    have hNe (c : A) : j≠i+(t c).offset := by
      intro he
      exact (not_le_of_gt h) (he ▸ cyclicBlockDistance_add_le_one (hOffset c) i)
    have hz (c : A) (V : J → P) : (t c).embed V (e (i,s,x)) (e (j,u,y))=0 :=
      (t c).embed_apply_eq_zero_of_offset_ne V s u i j x y (hNe c)
    rw [hEq,hDiff,hRem,Matrix.sum_apply,Matrix.sum_apply]
    constructor <;> apply Finset.sum_eq_zero <;>
      intro c _ <;>
      simp only [Matrix.sub_apply,GinibreShiftedTensorTerm.actual,GinibreShiftedTensorTerm.flat,
        GinibreShiftedTensorTerm.linear,hz,sub_zero]
  have hEntry (i j : J × (Bool × X)) :
      ‖E (e i) (e j)‖≤S*r i.1 ∧ ‖B₂ (e i) (e j)‖≤S*(r i.1)^2 := by
    rcases i with ⟨i,s,x⟩
    rcases j with ⟨j,u,y⟩
    rw [hEq,hDiff,hRem,Matrix.sum_apply,Matrix.sum_apply]
    have he (c : A) := (t c).norm_entry_deviation_and_remainder r hr
      (fun i ↦ (hBound i).trans hr₁) (hX c) (hY c) s u i j x y
    constructor
    · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun c _ ↦ (he c).1)).trans_eq ?_)
      change (∑ c, b c*r i)=(∑ c, b c)*r i
      rw [Finset.sum_mul]
    · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun c _ ↦ (he c).2)).trans_eq ?_)
      change (∑ c, b c*(r i)^2)=(∑ c, b c)*(r i)^2
      rw [Finset.sum_mul]
  have hC₀ : IsUnit B₀.det := (ginibreKronecker_one_det_inv G hA).1
  have hInv₀ : ‖B₀⁻¹‖≤K := by
    have he := (ginibreKronecker_one_det_inv (F:=X) G hA).2
    change B₀⁻¹=G⁻¹ ⊗ₖ (1:P) at he
    rw [he]
    exact (l2_norm_ginibreKronecker_one_le _).trans hInv
  let A₀ := B₀.submatrix e e
  let A₁ := B₁.submatrix e e
  let A₂ := B₂.submatrix e e
  have hA₀ : IsUnit A₀.det := by
    unfold A₀
    rwa [Matrix.det_submatrix_equiv_self]
  have hInvEq : A₀⁻¹=B₀⁻¹.submatrix e e := by
    apply Matrix.inv_eq_right_inv
    change B₀.submatrix e e*B₀⁻¹.submatrix e e=1
    rw [Matrix.submatrix_mul_equiv B₀ B₀⁻¹ e e e,Matrix.mul_nonsing_inv _ hC₀,Matrix.submatrix_one_equiv]
  have hInv₁ : ‖A₀⁻¹‖≤K := by rw [hInvEq,ginibreL2OperatorNorm_submatrix_equiv]; exact hInv₀
  have hBand₁ : ginibreBandedWithin (fun i j ↦ cyclicBlockDistance i.1 j.1) 1 (A₁+A₂) :=
    fun i j h ↦ (hBanded i j h).1
  have hBand₂ : ginibreBandedWithin (fun i j ↦ cyclicBlockDistance i.1 j.1) 1 A₂ :=
    fun i j h ↦ (hBanded i j h).2
  have hSmall' : K*((2*((1:ℕ):ℝ)+1)*w*(S*r₀))≤1/2 := by norm_num; exact hSmall
  obtain ⟨z,hDet,hZ⟩ := exists_ginibrePeriodicLogDetExpansion A₀ A₁ A₂ hA₀ 1 hBand₁ hBand₂
    (fun i ↦ S*r i) (fun i ↦ S*(r i)^2) (fun _ ↦ by positivity)
    (fun i j ↦ (hEntry i j).1) (fun i j ↦ (hEntry i j).2)
    (mul_nonneg hS hr₀) (fun i ↦ mul_le_mul_of_nonneg_left (hBound i) hS) hInv₁ hSmall'
  have hB : B₀+B₁+B₂=B := by unfold B₂; abel
  have he0 : A₀+A₁+A₂=B.submatrix e e := by
    exact congrArg (fun V : Q ↦ V.submatrix e e) hB
  rw [he0,Matrix.det_submatrix_equiv_self] at hDet
  have he1 : (A₀⁻¹*A₁).trace=(B₀⁻¹*B₁).trace := by
    rw [hInvEq,show A₁=B₁.submatrix e e from rfl,Matrix.submatrix_mul_equiv]
    exact ginibre_trace_submatrix_siteEdge _
  rw [he1] at hZ
  have he2 : A₀.det=B₀.det := Matrix.det_submatrix_equiv_self e B₀
  rw [he2] at hDet
  have hNorm (t : ℝ) (ht : 0≤t) (ht' : ∀ i, r i≤t) : ‖B-B₀‖≤(3*w*S)*t := by
    rw [← hEq,← ginibreL2OperatorNorm_submatrix_equiv E e]
    have hB : ginibreBandedWithin (fun i j ↦ cyclicBlockDistance i.1 j.1) 1 (E.submatrix e e) :=
      fun i j h ↦ (hBanded i j h).1
    have h := l2_norm_ginibrePeriodicBand_le _ hB (mul_nonneg hS ht)
      (fun i j ↦ (hEntry i j).1.trans (mul_le_mul_of_nonneg_left (ht' i.1) hS))
    refine h.trans_eq ?_
    change (2*((1:ℕ):ℝ)+1)*w*(S*t)=(3*w*S)*t
    push_cast
    ring
  have hInvSmall : ‖B₀⁻¹‖*‖B-B₀‖ ≤ 1/2 := by
    have hK : 0≤K := (norm_nonneg _).trans hInv₀
    exact (mul_le_mul hInv₀ (hNorm r₀ hr₀ hBound) (norm_nonneg _) hK).trans
      (by simpa only [mul_assoc] using hSmall)
  obtain ⟨hUnit,hBInv⟩ := isUnit_det_ginibrePerturbed_and_inverse_le B₀ B hC₀
    (by norm_num : (1/2:ℝ)<1) hInvSmall
  have hBInv' : ‖B⁻¹‖≤2*K := by
    norm_num at hBInv
    linarith only [hBInv,hInv₀]
  have ht (i : J) : r i≤Real.sqrt (∑ j, (r j)^2) := by
    apply (Real.le_sqrt (hr i) (Finset.sum_nonneg fun j _ ↦ sq_nonneg (r j))).mpr
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (r j)) (Finset.mem_univ i)
  refine ⟨hNorm _ (Real.sqrt_nonneg _) ht,⟨hUnit,hBInv'⟩,z,hDet,hZ.trans_eq ?_⟩
  simp only [Nat.cast_one,mul_pow,← Finset.mul_sum]
  change (2*1+1)*w^2*(K*(S*(∑ i, (r i)^2))+2*K^2*(S^2*(∑ i, (r i)^2)))=_
  ring

theorem exists_ginibreShiftedTensorDeterminantExpansion_and_norm [Nonempty F] [Nonempty H]
    (t : A → Term) (a : ℂ)
    (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det)
    (hOffset : ∀ c, (t c).offset=0 ∨ (t c).offset=1 ∨ (t c).offset=-1)
    (r : J → ℝ) {r₀ K : ℝ} (hr : ∀ i, 0≤r i) (hr₀ : 0≤r₀) (hr₁ : r₀≤1) (hBound : ∀ i, r i≤r₀)
    (C D : A → ℝ)
    (hX : ∀ c i, GinibreAffineMatrixControl (r i) (C c) ((t c).left i) (t c).flatLeft ((t c).linearLeft i))
    (hY : ∀ c i, GinibreAffineMatrixControl (r i) (D c) ((t c).right i) (t c).flatRight ((t c).linearRight i))
    (hInv : ‖(ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹‖≤K) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) a
    let B₀ := G ⊗ₖ (1:P)
    let B₁ : Q := ∑ c, (t c).linear
    let B : Q := ∑ c, (t c).actual
    let S := ∑ c, ‖(t c).scalar‖*
      (2*(C c)*‖(t c).flatRight‖+2*‖(t c).flatLeft‖*(D c)+4*(C c)*(D c))
    let w : ℝ := Fintype.card (Bool × X)
    (∑ c, (t c).flat)=B₀ →
    K*(3*w*(S*r₀))≤1/2 →
    ‖B-B₀‖≤(3*w*S)*Real.sqrt (∑ i, (r i)^2) ∧
    ∃ z : ℂ, B.det=B₀.det*Complex.exp z ∧
      ‖z-(B₀⁻¹*B₁).trace‖≤3*w^2*(K*S+2*K^2*S^2)*(∑ i, (r i)^2) := by
  intro G B₀ B₁ B S w hFlat hSmall
  obtain ⟨hNorm,_,hDet⟩ := exists_ginibreShiftedTensorDeterminantExpansion_and_inverse t a hA hOffset
    r hr hr₀ hr₁ hBound C D hX hY hInv hFlat hSmall
  exact ⟨hNorm,hDet⟩

theorem exists_ginibreShiftedTensorDeterminantExpansion [Nonempty F] [Nonempty H]
    (t : A → Term) (a : ℂ)
    (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det)
    (hOffset : ∀ c, (t c).offset=0 ∨ (t c).offset=1 ∨ (t c).offset=-1)
    (r : J → ℝ) {r₀ K : ℝ} (hr : ∀ i, 0≤r i) (hr₀ : 0≤r₀) (hr₁ : r₀≤1) (hBound : ∀ i, r i≤r₀)
    (C D : A → ℝ)
    (hX : ∀ c i, GinibreAffineMatrixControl (r i) (C c) ((t c).left i) (t c).flatLeft ((t c).linearLeft i))
    (hY : ∀ c i, GinibreAffineMatrixControl (r i) (D c) ((t c).right i) (t c).flatRight ((t c).linearRight i))
    (hInv : ‖(ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹‖≤K) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) a
    let B₀ := G ⊗ₖ (1:P)
    let B₁ : Q := ∑ c, (t c).linear
    let B : Q := ∑ c, (t c).actual
    let S := ∑ c, ‖(t c).scalar‖*
      (2*(C c)*‖(t c).flatRight‖+2*‖(t c).flatLeft‖*(D c)+4*(C c)*(D c))
    let w : ℝ := Fintype.card (Bool × X)
    (∑ c, (t c).flat)=B₀ →
    K*(3*w*(S*r₀))≤1/2 →
    ∃ z : ℂ, B.det=B₀.det*Complex.exp z ∧
      ‖z-(B₀⁻¹*B₁).trace‖≤3*w^2*(K*S+2*K^2*S^2)*(∑ i, (r i)^2) := by
  intro G B₀ B₁ B S w hFlat hSmall
  exact (exists_ginibreShiftedTensorDeterminantExpansion_and_norm t a hA hOffset r hr hr₀ hr₁
    hBound C D hX hY hInv hFlat hSmall).2

end NHBandPoisson
