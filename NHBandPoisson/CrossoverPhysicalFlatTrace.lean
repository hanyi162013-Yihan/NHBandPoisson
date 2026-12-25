module

public import NHBandPoisson.CrossoverPhysicalPinnedTrace
public import NHBandPoisson.CrossoverFlatLocalTraceCalibration
public import NHBandPoisson.CrossoverRingUngaugeSums

/-! The trace of the frozen physical perturbation can be studied
in the same scalar site-edge gauge as the Hilbert–Schmidt limit. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker Fin.CommRing Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "N" => J×P
local notation "M" => Matrix F F ℂ
local notation "D" => Matrix N N ℂ
local notation "U" => ComplexUnitary F
local notation "B" => Matrix ((J⊕J)×P) ((J⊕J)×P) ℂ

def crossoverPhysicalGaugedResidual (u : J→U) (X : D) : Matrix (N⊕N) (N⊕N) ℂ :=
  let V := (ginibreRingSiteFlavorUnitary u).val
  Matrix.fromBlocks 0 X (-(V*Xᴴ*Vᴴ)) 0

theorem ginibreRing_gauge_residual (u : J→U) (X : D) :
    let V := ginibreRingSiteFlavorUnitary u
    (ginibreAugmentedLeftUnitary V).val*ginibreResidualOffDiagonal X*
      (ginibreAugmentedRightUnitary V).val=crossoverPhysicalGaugedResidual u X := by
  intro V
  change Matrix.fromBlocks (1:D) 0 0 V.val*Matrix.fromBlocks 0 X (-Xᴴ) 0*
      Matrix.fromBlocks V.valᴴ 0 0 (1:D)=_
  simp only [crossoverPhysicalGaugedResidual,Matrix.fromBlocks_multiply,Matrix.zero_mul,
    Matrix.mul_zero,add_zero,zero_add,Matrix.one_mul,Matrix.mul_one,Matrix.mul_neg,Matrix.neg_mul,neg_zero,V]

theorem trace_crossoverPhysicalFlatResidual (a : ℂ) (u : J→U) (X : D) :
    let e := ginibreRingAugmentedTensorEquiv l (k+1)
    let G := ginibreRingGaugedAugmentedFlat l (k+1) a
    let H := ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:Matrix P P ℂ)
    (((crossoverRingUngaugeAugmented u G)⁻¹)*ginibreResidualOffDiagonal X).trace=
      (H⁻¹*(crossoverPhysicalGaugedResidual u X).submatrix e e).trace := by
  intro e G H
  let V := ginibreRingSiteFlavorUnitary u
  let L := (ginibreAugmentedLeftUnitary V).val
  let R := (ginibreAugmentedRightUnitary V).val
  have hG : G.submatrix e e=H := ginibreRingGaugedAugmented_flat a (1:U)
  rw [inv_crossoverRingUngaugeAugmented]
  change (R*G⁻¹*L*ginibreResidualOffDiagonal X).trace=_
  have hTr :
      (R*G⁻¹*L*ginibreResidualOffDiagonal X).trace =
        (G⁻¹*(L*ginibreResidualOffDiagonal X*R)).trace := by
    rw [show R*G⁻¹*L*ginibreResidualOffDiagonal X=
      R*(G⁻¹*(L*ginibreResidualOffDiagonal X)) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm R]
    simp only [Matrix.mul_assoc]
  rw [hTr,show L*ginibreResidualOffDiagonal X*R=crossoverPhysicalGaugedResidual u X from
    ginibreRing_gauge_residual u X,← hG,Matrix.inv_submatrix_equiv,
    Matrix.submatrix_mul_equiv G⁻¹ (crossoverPhysicalGaugedResidual u X) e e e,
    trace_ginibre_submatrix_equiv]

private theorem ginibreRingCausalSpatialBlock_flavorUnitary (u : J→U) (i j : J) :
    ginibreRingCausalSpatialBlock (ginibreRingSiteFlavorUnitary u).val i j=
      if i=j then (1:M) ⊗ₖ (u i).val else 0 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  by_cases h : i=j
  · subst j
    change (if (i,a)=(i,c) then (u i).val else 0) b d=
      (if i=i then (1:M) ⊗ₖ (u i).val else 0) (a,b) (c,d)
    by_cases hc : a=c <;> simp [hc]
  · change (if (i,a)=(j,c) then (u i).val else 0) b d=
      (if i=j then (1:M) ⊗ₖ (u i).val else 0) (a,b) (c,d)
    simp [h]

private theorem ginibreRingCausalSpatialBlock_conjTranspose (X : D) (i j : J) :
    ginibreRingCausalSpatialBlock Xᴴ i j=(ginibreRingCausalSpatialBlock X j i)ᴴ := rfl

private theorem ginibreRingCausalSpatialBlock_gauge_conjTranspose (u : J→U) (X : D) (i j : J) :
    let V := (ginibreRingSiteFlavorUnitary u).val
    let C := ginibreRingCausalSpatialBlock X j i
    ginibreRingCausalSpatialBlock (V*Xᴴ*Vᴴ) i j=
      (((1:M) ⊗ₖ (u i).val)*Cᴴ)*((1:M) ⊗ₖ (u j).valᴴ) := by
  intro V C
  simp only [ginibreRingCausalSpatialBlock_mul,ginibreRingCausalSpatialBlock_conjTranspose,
    V,ginibreRingCausalSpatialBlock_flavorUnitary]
  simp only [apply_ite (fun Z : Matrix P P ℂ ↦ Zᴴ),ite_mul,mul_ite,Matrix.zero_mul,Matrix.mul_zero,
    Matrix.conjTranspose_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,C]

theorem norm_crossoverPhysicalGaugedResidual_entry_le (u : J→U) (X : D) {C : ℝ}
    (hC : 0≤C) (hX : ∀ i j,‖X i j‖≤C) (i j : N⊕N) :
    ‖crossoverPhysicalGaugedResidual u X i j‖≤(Fintype.card P:ℝ)^2*C := by
  have hBound : C≤(Fintype.card P:ℝ)^2*C := by
    have h₁ : 1≤(Fintype.card P:ℝ) := by exact_mod_cast Fintype.card_pos
    exact le_mul_of_one_le_left hC (one_le_pow₀ h₁)
  rcases i with i|⟨i,p⟩ <;> rcases j with ⟨j,q⟩|j
  · simp only [crossoverPhysicalGaugedResidual,Matrix.fromBlocks_apply₁₁,Matrix.zero_apply,norm_zero]
    positivity
  · exact (hX i j).trans hBound
  · let V := (ginibreRingSiteFlavorUnitary u).val
    let A := (1:M) ⊗ₖ (u i).val
    let B₀ := (1:M) ⊗ₖ (u j).valᴴ
    let D₀ := (ginibreRingCausalSpatialBlock X j i)ᴴ
    change ‖-(ginibreRingCausalSpatialBlock (V*Xᴴ*Vᴴ) i j p q)‖≤_
    rw [norm_neg,ginibreRingCausalSpatialBlock_gauge_conjTranspose]
    change ‖(A*D₀*B₀) p q‖≤_
    have hA (r s : P) : ‖A r s‖≤1 := by
      rcases r with ⟨r,t⟩
      rcases s with ⟨s,v⟩
      unfold A
      rw [Matrix.kronecker_apply,Matrix.one_apply]
      split_ifs
      · simpa only [one_mul] using norm_complexUnitary_entry_le_one (u i) t v
      · simp
    have hB (r s : P) : ‖B₀ r s‖≤1 := by
      rcases r with ⟨r,t⟩
      rcases s with ⟨s,v⟩
      unfold B₀
      rw [Matrix.kronecker_apply,Matrix.one_apply]
      split_ifs
      · simpa only [one_mul,Matrix.conjTranspose_apply,norm_star] using norm_complexUnitary_entry_le_one (u j) v t
      · simp
    have hD (r s : P) : ‖D₀ r s‖≤C := by
      simp only [D₀,Matrix.conjTranspose_apply,norm_star]
      exact hX (j,s) (i,r)
    have hProd (s : P) : ‖(A*D₀) p s‖≤(Fintype.card P:ℝ)*C := by
      rw [Matrix.mul_apply]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g:=fun _ : P ↦ C) fun r _ ↦ ?_).trans_eq ?_)
      · rw [norm_mul]
        simpa only [one_mul] using mul_le_mul (hA p r) (hD r s) (norm_nonneg _) zero_le_one
      · simp [nsmul_eq_mul]
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g:=fun _ : P ↦ (Fintype.card P:ℝ)*C) fun s _ ↦ ?_).trans_eq ?_)
    · rw [norm_mul]
      simpa only [mul_one] using mul_le_mul (hProd s) (hB s q) (norm_nonneg _) (by positivity)
    · simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pow_two]
      ring
  · simp only [crossoverPhysicalGaugedResidual,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,norm_zero]
    positivity

theorem trace_crossoverPhysicalGaugedResidual_blocks (u : J→U) (X : D) (i j : J) :
    let e := ginibreRingAugmentedTensorEquiv l (k+1)
    let E := (crossoverPhysicalGaugedResidual u X).submatrix e e
    let A := ginibreRingCausalSpatialBlock X i j
    let C := ginibreRingCausalSpatialBlock X j i
    (ginibreSiteEdgeBlock E (.inl i) (.inl j)).trace=0 ∧
    (ginibreSiteEdgeBlock E (.inr i) (.inr j)).trace=0 ∧
    (ginibreSiteEdgeBlock E (.inl i) (.inr j)).trace=A.trace ∧
    (ginibreSiteEdgeBlock E (.inr i) (.inl j)).trace=
      -star (C*((1:M) ⊗ₖ ((u i).valᴴ*(u j).val))).trace := by
  intro e E A C
  let V := (ginibreRingSiteFlavorUnitary u).val
  have hBlock := ginibreRingCausalSpatialBlock_gauge_conjTranspose u X i j
  dsimp only at hBlock
  refine ⟨Matrix.trace_zero _ _,Matrix.trace_zero _ _,rfl,?_⟩
  change (-(ginibreRingCausalSpatialBlock (V*Xᴴ*Vᴴ) i j)).trace=_
  rw [hBlock,Matrix.trace_neg,Matrix.trace_mul_comm _ ((1:M) ⊗ₖ (u j).valᴴ),
    ← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]

end NHBandPoisson
