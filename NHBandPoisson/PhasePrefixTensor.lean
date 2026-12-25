module

public import NHBandPoisson.CompensatedHilbertSum
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! The compressed quadratic cancellation persists when a phase is
prepended to a product of phase spaces. -/

@[expose] public section

open scoped TensorProduct InnerProductSpace ComplexConjugate

namespace NHBandPoisson

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

noncomputable def phaseTensorSubmodule (U : Submodule ℂ E) (V : Submodule ℂ F) :
    Submodule ℂ (E ⊗[ℂ] F) :=
  Submodule.span ℂ {p | ∃ x ∈ U, ∃ y ∈ V, p=x ⊗ₜ[ℂ] y}

noncomputable def phasePrefixTensorMaps {n : ℕ} (M R : E →L[ℂ] E) (T : Fin n → F →L[ℂ] F) :
    Fin (n+1) → (E ⊗[ℂ] F) →L[ℂ] (E ⊗[ℂ] F) :=
  Fin.cases (TensorProduct.mapL R (ContinuousLinearMap.id ℂ F))
    (fun j ↦ TensorProduct.mapL M (T j))

@[simp] theorem phasePrefixTensorMaps_zero {n : ℕ} (M R : E →L[ℂ] E) (T : Fin n → F →L[ℂ] F) :
    phasePrefixTensorMaps M R T 0=TensorProduct.mapL R (ContinuousLinearMap.id ℂ F) :=
  Fin.cases_zero

@[simp] theorem phasePrefixTensorMaps_succ {n : ℕ} (M R : E →L[ℂ] E) (T : Fin n → F →L[ℂ] F)
    (j : Fin n) : phasePrefixTensorMaps M R T j.succ=TensorProduct.mapL M (T j) :=
  Fin.cases_succ j

theorem norm_phasePrefixTensorMaps_le {n : ℕ} (M R : E →L[ℂ] E) (T : Fin n → F →L[ℂ] F)
    (hM : ‖M‖≤1) (B : ℝ) (hR : ‖R‖≤B) (N : Fin n → ℝ) (hT : ∀ j, ‖T j‖≤N j)
    (j : Fin (n+1)) :
    ‖phasePrefixTensorMaps M R T j‖≤Fin.cons (α := fun _ ↦ ℝ) B N j := by
  refine Fin.cases ?_ (fun j ↦ ?_) j
  · simp only [phasePrefixTensorMaps_zero,Fin.cons_zero]
    exact (TensorProduct.norm_mapL_le _ _).trans
      ((mul_le_mul hR (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℂ F‖≤1)
        (norm_nonneg _) ((norm_nonneg R).trans hR)).trans_eq (mul_one _))
  · simp only [phasePrefixTensorMaps_succ,Fin.cons_succ]
    exact (TensorProduct.norm_mapL_le _ _).trans
      ((mul_le_mul hM (hT j) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))

theorem inner_mapL_eq_of_pair (R S : E →L[ℂ] E) (T V : F →L[ℂ] F)
    (hR : ∀ x y, ⟪R x,y⟫_ℂ=⟪x,S y⟫_ℂ) (hT : ∀ x y, ⟪T x,y⟫_ℂ=⟪x,V y⟫_ℂ)
    (x y : E ⊗[ℂ] F) :
    ⟪TensorProduct.mapL R T x,y⟫_ℂ=⟪x,TensorProduct.mapL S V y⟫_ℂ := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x₁ x₂ =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul y₁ y₂ =>
      simp only [TensorProduct.mapL_tmul,TensorProduct.inner_tmul,hR,hT]
    | add y y' hy hy' => simp only [map_add,inner_add_right,hy,hy']
  | add x x' hx hx' => simp only [map_add,inner_add_left,hx,hx']

theorem inner_phasePrefixTensorMaps_eq_of_pair {n : ℕ} (M R S : E →L[ℂ] E)
    (M' : E →L[ℂ] E) (T T' : Fin n → F →L[ℂ] F)
    (hM : ∀ x y, ⟪M x,y⟫_ℂ=⟪x,M' y⟫_ℂ) (hR : ∀ x y, ⟪R x,y⟫_ℂ=⟪x,S y⟫_ℂ)
    (hT : ∀ j x y, ⟪T j x,y⟫_ℂ=⟪x,T' j y⟫_ℂ)
    (j : Fin (n+1)) (x y : E ⊗[ℂ] F) :
    ⟪phasePrefixTensorMaps M R T j x,y⟫_ℂ=⟪x,phasePrefixTensorMaps M' S T' j y⟫_ℂ := by
  refine Fin.cases ?_ (fun j ↦ ?_) j
  · simp only [phasePrefixTensorMaps_zero]
    exact inner_mapL_eq_of_pair _ _ _ _ hR (fun _ _ ↦ rfl) x y
  · simp only [phasePrefixTensorMaps_succ]
    exact inner_mapL_eq_of_pair _ _ _ _ hM (hT j) x y

theorem inner_phasePrefixTensorMaps_compensated {n : ℕ}
    (M : E ≃ₗᵢ[ℂ] E) (R S : E →L[ℂ] E) (T T' : Fin n → F →L[ℂ] F)
    (U : Submodule ℂ E) (V : Submodule ℂ F) (t : ℝ)
    (hR : ∀ x∈U, ∀ y∈U, ⟪R x,M y⟫_ℂ=(t:ℂ)*⟪M.symm x,S y⟫_ℂ)
    (hTAdj : ∀ j x y, ⟪T j x,y⟫_ℂ=⟪x,T' j y⟫_ℂ)
    (hT : ∀ i j, i≠j → ∀ x∈V, ∀ y∈V, ⟪T i x,T j y⟫_ℂ=(t:ℂ)*⟪T' j x,T' i y⟫_ℂ) :
    ∀ i j : Fin (n+1), i≠j →
      ∀ x∈phaseTensorSubmodule U V, ∀ y∈phaseTensorSubmodule U V,
        ⟪phasePrefixTensorMaps M.toLinearIsometry.toContinuousLinearMap R T i x,
          phasePrefixTensorMaps M.toLinearIsometry.toContinuousLinearMap R T j y⟫_ℂ =
        (t:ℂ)*⟪phasePrefixTensorMaps M.symm.toLinearIsometry.toContinuousLinearMap S T' j x,
          phasePrefixTensorMaps M.symm.toLinearIsometry.toContinuousLinearMap S T' i y⟫_ℂ := by
  let A := phasePrefixTensorMaps M.toLinearIsometry.toContinuousLinearMap R T
  let B := phasePrefixTensorMaps M.symm.toLinearIsometry.toContinuousLinearMap S T'
  have hPure (i j : Fin (n+1)) (hij : i≠j)
      (x₁ : E) (hx₁ : x₁∈U) (x₂ : F) (hx₂ : x₂∈V)
      (y₁ : E) (hy₁ : y₁∈U) (y₂ : F) (hy₂ : y₂∈V) :
      ⟪A i (x₁ ⊗ₜ[ℂ] x₂), A j (y₁ ⊗ₜ[ℂ] y₂)⟫_ℂ =
        (t:ℂ)*⟪B j (x₁ ⊗ₜ[ℂ] x₂), B i (y₁ ⊗ₜ[ℂ] y₂)⟫_ℂ := by
    have hz (j' : Fin n) :
        ⟪R x₁,M y₁⟫_ℂ * ⟪x₂,T j' y₂⟫_ℂ =
          (t:ℂ)*(⟪M.symm x₁,S y₁⟫_ℂ*⟪T' j' x₂,y₂⟫_ℂ) := by
      have hAdj : ⟪x₂,T j' y₂⟫_ℂ=⟪T' j' x₂,y₂⟫_ℂ := by
        rw [← inner_conj_symm x₂ (T j' y₂),hTAdj j' y₂ x₂,inner_conj_symm]
      rw [hR x₁ hx₁ y₁ hy₁,hAdj,mul_assoc]
    revert j hij
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · intro j
      refine Fin.cases (fun h ↦ (h rfl).elim) (fun j' _ ↦ ?_) j
      simpa only [A,B,phasePrefixTensorMaps_zero,phasePrefixTensorMaps_succ,TensorProduct.mapL_tmul,
        TensorProduct.inner_tmul,ContinuousLinearMap.id_apply,
        LinearIsometry.coe_toContinuousLinearMap,LinearIsometryEquiv.coe_toLinearIsometry] using hz j'
    · intro j
      refine Fin.cases (fun _ ↦ ?_) (fun j' h ↦ ?_) j
      · have hSwap (j' : Fin n) :
            ⟪R y₁,M x₁⟫_ℂ * ⟪y₂,T j' x₂⟫_ℂ =
              (t:ℂ)*(⟪M.symm y₁,S x₁⟫_ℂ*⟪T' j' y₂,x₂⟫_ℂ) := by
          have hAdj : ⟪y₂,T j' x₂⟫_ℂ=⟪T' j' y₂,x₂⟫_ℂ := by
            rw [← inner_conj_symm y₂ (T j' x₂),hTAdj j' x₂ y₂,inner_conj_symm]
          rw [hR y₁ hy₁ x₁ hx₁,hAdj,mul_assoc]
        have h := congrArg (starRingEnd ℂ) (hSwap i')
        simpa only [A,B,phasePrefixTensorMaps_zero,phasePrefixTensorMaps_succ,TensorProduct.mapL_tmul,
          TensorProduct.inner_tmul,ContinuousLinearMap.id_apply,LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometryEquiv.coe_toLinearIsometry,
          map_mul,Complex.conj_ofReal,inner_conj_symm] using h
      · have hne : i'≠j' := fun h' ↦ h (congrArg Fin.succ h')
        simp only [A,B,phasePrefixTensorMaps_succ,TensorProduct.mapL_tmul,TensorProduct.inner_tmul,
          LinearIsometry.coe_toContinuousLinearMap,LinearIsometryEquiv.coe_toLinearIsometry,
          M.inner_map_map,M.symm.inner_map_map,
          hT i' j' hne x₂ hx₂ y₂ hy₂]
        ring
  intro i j hij x hx y hy
  change ⟪A i x,A j y⟫_ℂ=(t:ℂ)*⟪B j x,B i y⟫_ℂ
  refine Submodule.span_induction₂ (p := fun x y _ _ ↦ ⟪A i x,A j y⟫_ℂ=(t:ℂ)*⟪B j x,B i y⟫_ℂ)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨x₁,hx₁,x₂,hx₂,rfl⟩ ⟨y₁,hy₁,y₂,hy₂,rfl⟩
    exact hPure i j hij x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂
  · intro y _
    simp
  · intro x _
    simp
  · intro x x' y _ _ _ h₁ h₂
    simp only [map_add,inner_add_left,h₁,h₂,mul_add]
  · intro x y y' _ _ _ h₁ h₂
    simp only [map_add,inner_add_right,h₁,h₂,mul_add]
  · intro c x y _ _ h
    simp only [map_smul]
    have hA := inner_smul_left (𝕜 := ℂ) (A i x) (A j y) c
    have hB := inner_smul_left (𝕜 := ℂ) (B j x) (B i y) c
    change ⟪c • A i x,A j y⟫_ℂ=(t:ℂ)*⟪c • B j x,B i y⟫_ℂ
    rw [hA,hB,h]
    ring
  · intro c x y _ _ h
    simp only [map_smul]
    have hA := inner_smul_right (𝕜 := ℂ) (A i x) (A j y) c
    have hB := inner_smul_right (𝕜 := ℂ) (B j x) (B i y) c
    change ⟪A i x,c • A j y⟫_ℂ=(t:ℂ)*⟪B j x,c • B i y⟫_ℂ
    rw [hA,hB,h]
    ring

end NHBandPoisson
