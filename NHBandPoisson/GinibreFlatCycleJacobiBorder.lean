module

public import NHBandPoisson.GinibreFlatJacobiBorder
public import NHBandPoisson.GinibreRingSpecialJacobi
public import NHBandPoisson.GinibreRingAugmentedInverse


/-! Cyclic mode coordinates identify the constant block normals with the
flat tensor normals used in the explicit Jacobi calculation. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker

namespace NHBandPoisson

def ginibreFlatJacobiColumnEquiv (X : Type*) : ((Unit⊕Unit)×X) ≃ (X⊕X) where
  toFun p := p.1.elim (fun _ ↦ .inl p.2) (fun _ ↦ .inr p.2)
  invFun q := q.elim (fun x ↦ (.inl (),x)) (fun x ↦ (.inr (),x))
  left_inv := by rintro ⟨⟨⟩|⟨⟩,x⟩ <;> rfl
  right_inv := by rintro (x|x) <;> rfl

def ginibreFlatJacobiRowEquiv (l : ℕ) (X : Type*) :
    ((Fin (l+1)⊕Fin (l+1))×X) ≃ (((X×Fin l)⊕X)⊕((X×Fin l)⊕X)) :=
  let e := ginibreCycleModeToRingIndex l X
  (Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr e.symm e.symm)

theorem ginibreCycleFlatPairedNormals_submatrix_tensor {X : Type*} [Fintype X] [DecidableEq X] (l : ℕ) :
    (ginibreCycleFlatPairedNormals l X).submatrix
      (ginibreFlatJacobiRowEquiv l X) (ginibreFlatJacobiColumnEquiv X)=
      ginibreFlatJacobiTensorNormals l X := by
  have hN (i : Fin (l+1)) (x y : X) :
      ginibreCycleNormalColumns l ((ginibreCycleModeToRingIndex l X).symm (i,x)) y=
        (ginibreFlatNormalVector l) i ()*(1:Matrix X X ℂ) x y := by
    unfold ginibreCycleNormalColumns
    rw [Matrix.submatrix_apply]
    have he : ginibreCycleModeEquiv l X ((ginibreCycleModeToRingIndex l X).symm (i,x))=(x,i) := by
      simp [ginibreCycleModeToRingIndex]
    rw [he]
    simp [ginibreConstantSiteFrame,ginibreFlatNormalVector,Nat.cast_add]
  ext ⟨i|i,x⟩ ⟨⟨⟩|⟨⟩,y⟩
  all_goals
    simp [ginibreFlatJacobiTensorNormals,ginibreFlatJacobiRowEquiv,ginibreFlatJacobiColumnEquiv,
      ginibreCycleFlatPairedNormals,ginibreFlatPairedNormalVector,Matrix.submatrix_apply,
      Matrix.kronecker_apply,Equiv.sumProdDistrib,hN]

variable {l k : ℕ}
local notation "F" => Fin k
local notation "X" => F×F

set_option maxHeartbeats 3400000 in
theorem det_ginibreFlatCycleJacobiBorder (a : ℂ) {δ : ℝ} (hδ : 0<δ) (ha : δ≤1-‖a‖^2) :
    let e := ginibreCycleModeToRingIndex l X
    let ee := Equiv.sumCongr e e
    let T₀ := (ginibreRingGaugedAugmentedFlat l k a).submatrix ee ee
    let W := ginibreCycleFlatPairedNormals l X
    (Wᴴ*T₀⁻¹*W).det=((3/2:ℂ)*(((1-‖a‖^2:ℝ):ℂ)⁻¹))^(Fintype.card X) := by
  intro e ee T₀ W
  let f := ginibreFlatJacobiRowEquiv l X
  let p := ginibreFlatJacobiColumnEquiv X
  have hf : ee ∘ f=ginibreRingAugmentedTensorEquiv l k := by
    funext w
    obtain ⟨i|i,x⟩ := w <;>
      simp [ee,f,ginibreFlatJacobiRowEquiv,ginibreRingAugmentedTensorEquiv,Equiv.sumProdDistrib,e]
  have hT : T₀.submatrix f f=ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:Matrix X X ℂ) := by
    unfold T₀
    rw [Matrix.submatrix_submatrix,hf,ginibreRingGaugedAugmentedFlat]
    exact ginibreRingGaugedAugmented_flat a (1:ComplexUnitary F)
  have hW : W.submatrix f p=ginibreFlatJacobiTensorNormals l X := ginibreCycleFlatPairedNormals_submatrix_tensor l
  rw [← Matrix.det_submatrix_equiv_self p (Wᴴ*T₀⁻¹*W),
    ← Matrix.submatrix_mul_equiv (Wᴴ*T₀⁻¹) W p f p,
    ← Matrix.submatrix_mul_equiv Wᴴ T₀⁻¹ p f f,← Matrix.conjTranspose_submatrix,hW,
    ← Matrix.inv_submatrix_equiv,hT]
  exact det_ginibreFlatJacobiTensorNormals a hδ ha

end NHBandPoisson
