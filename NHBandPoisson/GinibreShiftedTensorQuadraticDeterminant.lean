module

public import NHBandPoisson.GinibreQuadraticTensorEntry
public import NHBandPoisson.GinibreShiftedTensorDeterminant
public import NHBandPoisson.CrossoverBlockPeriodicQuadraticDeterminant
public import NHBandPoisson.CrossoverEdgeFrobeniusContraction

/-! The local quadratic tensor rule gives a single cyclic determinant
expansion with a cubic error controlled by the total increment energy. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator Fin.CommRing Kronecker

namespace NHBandPoisson

variable {l : ℕ} {F H A : Type*} [Fintype F] [DecidableEq F] [Fintype H] [DecidableEq H] [Fintype A]
local notation "J" => Fin (l+1)
local notation "X" => F×H
local notation "M" => Matrix F F ℂ
local notation "N" => Matrix H H ℂ
local notation "P" => Matrix X X ℂ
local notation "I" => (J⊕J)×X
local notation "G" => Matrix I I ℂ
local notation "Term" => GinibreShiftedTensorTerm l F H

namespace GinibreShiftedTensorTerm

def quadraticTensor (t : Term) (L : J→M) (R : J→N) (i : J) : P :=
  t.scalar • (t.flatLeft ⊗ₖ R i+t.linearLeft i ⊗ₖ t.linearRight i+L i ⊗ₖ t.flatRight)

def quadratic (t : Term) (L : J→M) (R : J→N) : G := t.embed (t.quadraticTensor L R)

set_option maxHeartbeats 5900000 in
theorem norm_entry_quadratic_remainder (t : Term) (L : J→M) (R : J→N) {C D : ℝ}
    (r : J→ℝ) (hr : ∀ i, 0≤r i) (hr₁ : ∀ i, r i≤1)
    (hX : ∀ i, GinibreQuadraticMatrixControl (r i) C (t.left i) t.flatLeft (t.linearLeft i) (L i))
    (hY : ∀ i, GinibreQuadraticMatrixControl (r i) D (t.right i) t.flatRight (t.linearRight i) (R i))
    (s u : Bool) (i j : J) (a b : X) :
    let E := (ginibreSiteEdgeLabel s i,a)
    let F := (ginibreSiteEdgeLabel u j,b)
    let K := 30*‖t.scalar‖*C*D
    ‖(t.actual-t.flat) E F‖≤K*r i ∧ ‖t.linear E F‖≤K*r i ∧
    ‖(t.actual-t.flat-t.linear) E F‖≤K*(r i)^2 ∧
    ‖(t.actual-t.flat-t.linear-t.quadratic L R) E F‖≤K*(r i)^3 := by
  intro E F K
  have hK : 0≤K := by
    have hC := (hX i).constant_nonneg
    have hD := (hY i).constant_nonneg
    unfold K
    positivity
  simp only [E,F,actual,flat,linear,quadratic,embed,Matrix.sub_apply,ginibreShiftedBlockPerturbation_apply_labels]
  split_ifs
  · have hL : t.linearTensor i=t.scalar • (t.flatLeft ⊗ₖ t.linearRight i+t.linearLeft i ⊗ₖ t.flatRight) := by
      unfold linearTensor
      rw [add_comm]
    simpa only [tensor,flatTensor,quadraticTensor,hL,Matrix.sub_apply,K] using
      ginibreQuadraticMatrixControl_tensor_entry (hX i) (hY i) (hr i) (hr₁ i) t.scalar a b
  · simp only [sub_zero,norm_zero]
    exact ⟨mul_nonneg hK (hr i),mul_nonneg hK (hr i),mul_nonneg hK (sq_nonneg _),mul_nonneg hK (pow_nonneg (hr i) _)⟩

end GinibreShiftedTensorTerm

set_option maxHeartbeats 15000000 in
theorem exists_ginibreShiftedTensorQuadraticDeterminant_withEnergyBound [Nonempty F] [Nonempty H]
    (t : A→Term) (L : A→J→M) (R : A→J→N) (a : ℂ)
    (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det)
    (hOffset : ∀ c, (t c).offset=0 ∨ (t c).offset=1 ∨ (t c).offset=-1)
    (r : J→ℝ) {ρ K : ℝ} (hρ : 0≤ρ) (hρ₁ : ρ≤1) (hr : ∀ i, 0≤r i ∧ r i≤ρ) (hK : 0≤K)
    (C D : A→ℝ)
    (hX : ∀ c i, GinibreQuadraticMatrixControl (r i) (C c) ((t c).left i) (t c).flatLeft ((t c).linearLeft i) (L c i))
    (hY : ∀ c i, GinibreQuadraticMatrixControl (r i) (D c) ((t c).right i) (t c).flatRight ((t c).linearRight i) (R c i))
    (hInv : ‖(ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹‖≤K) :
    let B₀ := ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:P)
    let B₁ : G := ∑ c, (t c).linear
    let B₂ : G := ∑ c, (t c).quadratic (L c) (R c)
    let B : G := ∑ c, (t c).actual
    let b : ℝ := ∑ c, 30*‖(t c).scalar‖*C c*D c
    let q : ℝ := Fintype.card (Bool×X)
    (∑ c, (t c).flat)=B₀ → K*(3*q*b*ρ)≤1/2 →
    ∃ z : ℂ, B.det=B₀.det*Complex.exp z ∧
      ‖z-((B₀⁻¹*B₁).trace+crossoverEdgeTraceLogCoefficient B₀ B₁ B₂)‖≤
        (18*q^3*(K*b)^3+3*q^2*(K*b)+4*q^2*(K*b)^2)*ρ*(∑ i, (r i)^2) ∧
      ∃ u : ℂ, B.det=B₀.det*Complex.exp u ∧
        ‖u-(B₀⁻¹*B₁).trace‖≤3*q^2*(K*b+2*(K*b)^2)*(∑ i,(r i)^2) := by
  intro B₀ B₁ B₂ B b q hFlat hSmall
  let e := ginibreSpatialSiteEdgeEquiv l X
  let U c := (t c).actual-(t c).flat
  let V c := U c-(t c).linear
  let W c := V c-(t c).quadratic (L c) (R c)
  let T : G := B-B₀-B₁-B₂
  let b₀ (c : A) := 30*‖(t c).scalar‖*C c*D c
  have hb₀ (c : A) : 0≤b₀ c := by
    have hC := (hX c 0).constant_nonneg
    have hD := (hY c 0).constant_nonneg
    unfold b₀
    positivity
  have hb : 0≤b := Finset.sum_nonneg fun c _ ↦ hb₀ c
  have hU : (∑ c,U c)=B-B₀ := by simp only [U,Finset.sum_sub_distrib,hFlat,B]
  have hV : (∑ c,V c)=B-B₀-B₁ := by rw [show (∑ c,V c)=(∑ c,U c)-B₁ by simp only [V,Finset.sum_sub_distrib,B₁],hU]
  have hW : (∑ c,W c)=T := by simp only [W,Finset.sum_sub_distrib,hV,T,B₂]
  have hTotal : B₁+B₂+T=∑ c,U c := by rw [hU]; unfold T; abel
  have hAfter : B₂+T=∑ c,V c := by rw [hV]; unfold T; abel
  have hLocal (c : A) (i j : J×(Bool×X)) :
      ‖U c (e i) (e j)‖≤b₀ c*r i.1 ∧ ‖(t c).linear (e i) (e j)‖≤b₀ c*r i.1 ∧
      ‖V c (e i) (e j)‖≤b₀ c*(r i.1)^2 ∧ ‖W c (e i) (e j)‖≤b₀ c*(r i.1)^3 := by
    obtain ⟨i,s,p⟩ := i
    obtain ⟨j,u,z⟩ := j
    exact (t c).norm_entry_quadratic_remainder (L c) (R c) r
      (fun i ↦ (hr i).1) (fun i ↦ (hr i).2.trans hρ₁) (hX c) (hY c) s u i j p z
  have hRow (f : A→G) (p : ℕ) (hf : ∀ c (i j : J×(Bool×X)), ‖f c (e i) (e j)‖≤b₀ c*(r i.1)^p)
      (i j : J×(Bool×X)) : ‖(∑ c,f c) (e i) (e j)‖≤b*(r i.1)^p := by
    rw [Matrix.sum_apply]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ ↦ hf c i j).trans_eq (Finset.sum_mul _ _ _).symm)
  have hZero (c : A) (i j : J×(Bool×X)) (h : 1<cyclicBlockDistance i.1 j.1) :
      U c (e i) (e j)=0 ∧ (t c).linear (e i) (e j)=0 ∧ V c (e i) (e j)=0 ∧ W c (e i) (e j)=0 := by
    obtain ⟨i,s,p⟩ := i
    obtain ⟨j,u,z⟩ := j
    have hn : j≠i+(t c).offset := fun he ↦ h.not_ge (he ▸ cyclicBlockDistance_add_le_one (hOffset c) i)
    have hz (Z : J→P) : (t c).embed Z (e (i,s,p)) (e (j,u,z))=0 :=
      (t c).embed_apply_eq_zero_of_offset_ne Z s u i j p z hn
    simp only [U,V,W,GinibreShiftedTensorTerm.actual,GinibreShiftedTensorTerm.flat,
      GinibreShiftedTensorTerm.linear,GinibreShiftedTensorTerm.quadratic,Matrix.sub_apply,hz,sub_zero,and_self]
  have hBand (f : A→G) (hf : ∀ c (i j : J×(Bool×X)), 1<cyclicBlockDistance i.1 j.1 → f c (e i) (e j)=0) :
      ginibreBandedWithin (fun i j : J×(Bool×X) ↦ cyclicBlockDistance i.1 j.1) 1 ((∑ c,f c).submatrix e e) := by
    intro i j hij
    rw [Matrix.submatrix_apply,Matrix.sum_apply]
    exact Finset.sum_eq_zero fun c _ ↦ hf c i j hij
  have hUband := hBand U (fun c i j h ↦ (hZero c i j h).1)
  have hLband := hBand (fun c ↦ (t c).linear) (fun c i j h ↦ (hZero c i j h).2.1)
  have hVband := hBand V (fun c i j h ↦ (hZero c i j h).2.2.1)
  have hWband := hBand W (fun c i j h ↦ (hZero c i j h).2.2.2)
  have hUrow := hRow U 1 (fun c i j ↦ by simpa only [pow_one] using (hLocal c i j).1)
  have hLrow := hRow (fun c ↦ (t c).linear) 1 (fun c i j ↦ by simpa only [pow_one] using (hLocal c i j).2.1)
  have hVrow := hRow V 2 (fun c i j ↦ (hLocal c i j).2.2.1)
  have hWrow := hRow W 3 (fun c i j ↦ (hLocal c i j).2.2.2)
  let A₀ := B₀.submatrix e e
  let A₁ := B₁.submatrix e e
  let A₂ := B₂.submatrix e e
  let A₃ := T.submatrix e e
  have hTotal' : A₁+A₂+A₃=(∑ c,U c).submatrix e e :=
    congrArg (fun Z : G ↦ Z.submatrix e e) hTotal
  have hAfter' : A₂+A₃=(∑ c,V c).submatrix e e :=
    congrArg (fun Z : G ↦ Z.submatrix e e) hAfter
  rw [← hTotal'] at hUband
  rw [← hAfter'] at hVband
  rw [hW] at hWband hWrow
  have hUrow' (i j : J×(Bool×X)) : ‖(A₁+A₂+A₃) i j‖≤b*r i.1 := by
    rw [hTotal']; simpa only [Matrix.submatrix_apply,pow_one] using hUrow i j
  have hLrow' (i j : J×(Bool×X)) : ‖A₁ i j‖≤b*r i.1 := by
    simpa only [A₁,B₁,Matrix.submatrix_apply,pow_one] using hLrow i j
  have hVrow' (i j : J×(Bool×X)) : ‖(A₂+A₃) i j‖≤b*(r i.1)^2 := by
    rw [hAfter']; exact hVrow i j
  have hA₀ : IsUnit A₀.det := by
    rw [Matrix.det_submatrix_equiv_self]
    exact (ginibreKronecker_one_det_inv _ hA).1
  have hInv₀ : ‖A₀⁻¹‖≤K := by
    unfold A₀
    rw [Matrix.inv_submatrix_equiv,ginibreL2OperatorNorm_submatrix_equiv]
    have h := (ginibreKronecker_one_det_inv (F:=F×H) _ hA).2
    change B₀⁻¹=_ at h
    rw [h]
    exact (l2_norm_ginibreKronecker_one_le _).trans hInv
  obtain ⟨z,hDet,hErr⟩ := exists_crossoverBlockPeriodicQuadraticDeterminant A₀ A₁ A₂ A₃ hA₀ r
    hK hb hρ hr hInv₀ hSmall hUband hLband hVband hWband hUrow' hLrow' hVrow' hWrow
  have hFull : A₀+A₁+A₂+A₃=B.submatrix e e := by
    have hB : B₀+B₁+B₂+T=B := by unfold T; abel
    exact congrArg (fun Z : G ↦ Z.submatrix e e) hB
  rw [hFull,Matrix.det_submatrix_equiv_self] at hDet
  have hA₀det : A₀.det=B₀.det := Matrix.det_submatrix_equiv_self e B₀
  rw [hA₀det] at hDet
  refine ⟨z,hDet,?_,?_⟩
  · have hTrace : (A₀⁻¹*(A₁+A₂)).trace-((A₀⁻¹*A₁)*(A₀⁻¹*A₁)).trace/2=
        (B₀⁻¹*B₁).trace+crossoverEdgeTraceLogCoefficient B₀ B₁ B₂ := by
      have hSum : A₁+A₂=(B₁+B₂).submatrix e e := rfl
      rw [hSum]
      simp only [A₀,A₁,Matrix.inv_submatrix_equiv,Matrix.submatrix_mul_equiv,trace_ginibre_submatrix_equiv,
        crossoverEdgeTraceLogCoefficient,pow_two,Matrix.mul_add,Matrix.trace_add]
      ring
    rwa [hTrace] at hErr

  · have hReg : K*((2*((1:ℕ):ℝ)+1)*(Fintype.card (Bool×X):ℝ)*(b*ρ))≤1/2 := by
      change K*((2*((1:ℕ):ℝ)+1)*q*(b*ρ))≤1/2
      norm_num only [Nat.cast_one]
      convert hSmall using 1 <;> ring
    obtain ⟨u,hu,hBound⟩ := exists_ginibrePeriodicLogDetExpansion A₀ A₁ (A₂+A₃) hA₀ 1
      (by simpa only [add_assoc] using hUband) hVband
      (fun i ↦ b*r i) (fun i ↦ b*(r i)^2) (fun _ ↦ by positivity)
      (fun i j ↦ by simpa only [add_assoc] using hUrow' i j) hVrow' (mul_nonneg hb hρ)
      (fun i ↦ mul_le_mul_of_nonneg_left (hr i).2 hb) hInv₀ hReg
    rw [← add_assoc,hFull,Matrix.det_submatrix_equiv_self,hA₀det] at hu
    have hTr : (A₀⁻¹*A₁).trace=(B₀⁻¹*B₁).trace := by
      simp only [A₀,A₁,Matrix.inv_submatrix_equiv,Matrix.submatrix_mul_equiv,trace_ginibre_submatrix_equiv]
    rw [hTr] at hBound
    refine ⟨u,hu,hBound.trans_eq ?_⟩
    simp only [Nat.cast_one,mul_pow,← Finset.mul_sum]
    change (2*1+1)*q^2*(K*(b*(∑ i,(r i)^2))+2*K^2*(b^2*(∑ i,(r i)^2)))=_
    ring

theorem exists_ginibreShiftedTensorQuadraticDeterminant [Nonempty F] [Nonempty H]
    (t : A→Term) (L : A→J→M) (R : A→J→N) (a : ℂ)
    (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det)
    (hOffset : ∀ c, (t c).offset=0 ∨ (t c).offset=1 ∨ (t c).offset=-1)
    (r : J→ℝ) {ρ K : ℝ} (hρ : 0≤ρ) (hρ₁ : ρ≤1) (hr : ∀ i, 0≤r i ∧ r i≤ρ) (hK : 0≤K)
    (C D : A→ℝ)
    (hX : ∀ c i, GinibreQuadraticMatrixControl (r i) (C c) ((t c).left i) (t c).flatLeft ((t c).linearLeft i) (L c i))
    (hY : ∀ c i, GinibreQuadraticMatrixControl (r i) (D c) ((t c).right i) (t c).flatRight ((t c).linearRight i) (R c i))
    (hInv : ‖(ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹‖≤K) :
    let B₀ := ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:P)
    let B₁ : G := ∑ c, (t c).linear
    let B₂ : G := ∑ c, (t c).quadratic (L c) (R c)
    let B : G := ∑ c, (t c).actual
    let b : ℝ := ∑ c, 30*‖(t c).scalar‖*C c*D c
    let q : ℝ := Fintype.card (Bool×X)
    (∑ c, (t c).flat)=B₀ → K*(3*q*b*ρ)≤1/2 →
    ∃ z : ℂ, B.det=B₀.det*Complex.exp z ∧
      ‖z-((B₀⁻¹*B₁).trace+crossoverEdgeTraceLogCoefficient B₀ B₁ B₂)‖≤
        (18*q^3*(K*b)^3+3*q^2*(K*b)+4*q^2*(K*b)^2)*ρ*(∑ i, (r i)^2) := by
  intro B₀ B₁ B₂ B b q hFlat hSmall
  obtain ⟨z,hz,hErr,_⟩ := exists_ginibreShiftedTensorQuadraticDeterminant_withEnergyBound t L R a hA hOffset r hρ hρ₁ hr hK
    C D hX hY hInv hFlat hSmall
  exact ⟨z,hz,hErr⟩

end NHBandPoisson
