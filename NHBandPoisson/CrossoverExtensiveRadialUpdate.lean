module

public import NHBandPoisson.CrossoverPhysicalBaseLimit
public import NHBandPoisson.CrossoverPhysicalIdealKernel
public import NHBandPoisson.CrossoverPhysicalIdealBounds

/-! A change in the radial shift updates only the site block. Against
the flat inverse, its trace depends only on the radial matrix traces. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped BigOperators Kronecker Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "J" => Fin (l+1)
local notation "I" => J×P
local notation "M" => Matrix F F ℂ
local notation "H" => Matrix P P ℂ
local notation "A" => Matrix (I⊕I) (I⊕I) ℂ
local notation "U" => ComplexUnitary F
local notation "HS" => ginibreComplexFrobeniusSq

def crossoverExtensiveRadialUpdate (D : J→M) : A :=
  Matrix.fromBlocks (crossoverFrameDiagonal (fun i ↦ (1:M) ⊗ₖ D i)) 0 0 0

theorem ginibreRingGaugedAugmented_sub_radial (g h R S : J→M) (u : J→U) (a : ℂ) :
    ginibreRingGaugedAugmented g h R u a-ginibreRingGaugedAugmented g h S u a=
      crossoverExtensiveRadialUpdate (R-S) := by
  ext (⟨i,p,q⟩|⟨i,p,q⟩) (⟨j,r,s⟩|⟨j,r,s⟩)
  · change (if i=j ∧ p=r then R i q s else 0)-(if i=j ∧ p=r then S i q s else 0)=_
    rw [show (crossoverExtensiveRadialUpdate (R-S) : A) (.inl (i,p,q)) (.inl (j,r,s)) =
      ginibreRingCausalSpatialBlock (crossoverFrameDiagonal (fun i ↦ (1:M) ⊗ₖ (R-S) i)) i j (p,q) (r,s) from rfl,
      crossoverFrameDiagonal_spatialBlock]
    by_cases hij : i=j <;> by_cases hpr : p=r <;>
      simp [hij,hpr,Matrix.kronecker_apply,Matrix.one_apply,Pi.sub_apply]
  · exact sub_self _
  · exact sub_self _
  · exact sub_self _

theorem crossoverExtensiveRadialUpdate_reindex (D : J→M) :
    let e := ginibreRingAugmentedTensorEquiv l (k+1)
    let V (i : J⊕J) := i.elim (fun j ↦ (1:M) ⊗ₖ D j) (fun _ ↦ (0:H))
    (crossoverExtensiveRadialUpdate D).submatrix e e=
      (fun i j ↦ if i.1=j.1 then (V i.1) i.2 j.2 else 0) := by
  intro e V
  ext ⟨i,p⟩ ⟨j,q⟩
  rcases i with i|i <;> rcases j with j|j
  · change ginibreRingCausalSpatialBlock (crossoverFrameDiagonal (fun i ↦ (1:M) ⊗ₖ D i)) i j p q=_
    rw [crossoverFrameDiagonal_spatialBlock]
    by_cases h : i=j
    · subst j
      simp [V]
    · simp [h,V]
  · simp [e,crossoverExtensiveRadialUpdate,ginibreRingAugmentedTensorEquiv,V]
  · simp [e,crossoverExtensiveRadialUpdate,ginibreRingAugmentedTensorEquiv,V]
  · simp [e,crossoverExtensiveRadialUpdate,ginibreRingAugmentedTensorEquiv,V]

set_option maxHeartbeats 1900000 in
theorem trace_crossoverExtensiveRadialUpdate_flat (a : ℂ) (D : J→M) :
    let F₀ := ginibreRingGaugedAugmentedFlat l (k+1) a
    let V := (ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹
    (F₀⁻¹*crossoverExtensiveRadialUpdate D).trace=
      (k+1:ℂ)*∑ i : J,V (.inl i) (.inl i)*(D i).trace := by
  intro F₀ V
  let e := ginibreRingAugmentedTensorEquiv l (k+1)
  have hF : (F₀⁻¹).submatrix e e=V ⊗ₖ (1:H) := by
    rw [← Matrix.inv_submatrix_equiv,show F₀.submatrix e e=
      ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:H) from ginibreRingGaugedAugmented_flat a (1:U),
      Matrix.inv_kronecker,inv_one]
  rw [← trace_ginibre_submatrix_equiv _ e,← Matrix.submatrix_mul_equiv F₀⁻¹ (crossoverExtensiveRadialUpdate D) e e e,
    hF,crossoverExtensiveRadialUpdate_reindex]
  let B (i : J⊕J) := i.elim (fun j ↦ (1:M) ⊗ₖ D j) (fun _ ↦ (0:H))
  let K : Matrix ((J⊕J)×P) ((J⊕J)×P) ℂ :=
    fun i j ↦ if i.1=j.1 then (B i.1) i.2 j.2 else 0
  change ((V ⊗ₖ (1:H))*K).trace=_
  have hDiag (i : J⊕J) (p : P) : (((V ⊗ₖ (1:H))*K) (i,p) (i,p))=
      V i i*(B i) p p := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [K,Matrix.kronecker_apply,Matrix.one_apply,ite_mul,mul_ite,mul_zero,zero_mul,mul_one]
    have h (j : J⊕J) :
        (∑ q : P,if j=i then if p=q then V i j*B j q p else 0 else 0)=
        if j=i then V i j*B j p p else 0 := by
      by_cases hj : j=i <;> simp [hj]
    calc
      _ = ∑ j : J⊕J,if j=i then V i j*B j p p else 0 :=
        Finset.sum_congr rfl fun j _ ↦ h j
      _ = _ := by rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ i)]
  rw [Matrix.trace,Fintype.sum_prod_type]
  simp only [Matrix.diag_apply,hDiag,← Finset.mul_sum]
  change (∑ i : J⊕J,V i i*(B i).trace)=_
  simp only [Fintype.sum_sum_type,B,Sum.elim_inl,Sum.elim_inr,Matrix.trace_zero,mul_zero,
    Finset.sum_const_zero,add_zero,Matrix.trace_kronecker,Matrix.trace_one,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem crossoverExtensiveRadialUpdate_entry_le (D : J→M) {b : ℝ} (hb : 0≤b)
    (h : ∀ i,‖D i‖≤b) :
    ∀ i j,‖crossoverExtensiveRadialUpdate D i j‖≤b := by
  rintro (⟨i,p,q⟩|i) (⟨j,r,s⟩|j)
  · change ‖ginibreRingCausalSpatialBlock (crossoverFrameDiagonal (fun i ↦ (1:M) ⊗ₖ D i)) i j (p,q) (r,s)‖≤b
    rw [crossoverFrameDiagonal_spatialBlock]
    by_cases hij : i=j
    · simp only [hij,ite_true,Matrix.kronecker_apply,norm_mul]
      have hp : ‖(1:M) p r‖≤1 := (norm_entry_le_ginibreL2OperatorNorm _ _ _).trans_eq norm_one
      exact (mul_le_mul hp ((norm_entry_le_ginibreL2OperatorNorm _ _ _).trans (h j)) (norm_nonneg _) zero_le_one
        ).trans_eq (one_mul _)
    · simpa only [hij,ite_false,Matrix.zero_apply,norm_zero] using hb
  · simpa only [crossoverExtensiveRadialUpdate,Matrix.fromBlocks_apply₁₂,Matrix.zero_apply,norm_zero] using hb
  · simpa only [crossoverExtensiveRadialUpdate,Matrix.fromBlocks_apply₂₁,Matrix.zero_apply,norm_zero] using hb
  · simpa only [crossoverExtensiveRadialUpdate,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,norm_zero] using hb

theorem ginibreComplexFrobeniusSq_crossoverExtensiveRadialUpdate_le
    (D : J→M) {b : ℝ} (hb : 0≤b) (h : ∀ i,‖D i‖≤b) :
    HS (crossoverExtensiveRadialUpdate D)≤(l+1:ℝ)*(Fintype.card P:ℝ)^2*b^2 := by
  have hE := crossoverExtensiveRadialUpdate_entry_le D hb h
  unfold ginibreComplexFrobeniusSq
  calc
    _ ≤ ∑ j : I⊕I,∑ i : I⊕I,match i,j with
        | .inl i,.inl j => if i.1=j.1 then b^2 else 0
        | _,_ => 0 := by
      apply Finset.sum_le_sum
      rintro (j|j) _
      all_goals apply Finset.sum_le_sum; rintro (i|i) _
      · by_cases hh : i.1=j.1
        · simpa only [hh,ite_true] using pow_le_pow_left₀ (norm_nonneg _) (hE (.inl i) (.inl j)) 2
        · change ‖ginibreRingCausalSpatialBlock (crossoverFrameDiagonal (fun i ↦ (1:M) ⊗ₖ D i))
            i.1 j.1 i.2 j.2‖^2≤_
          simp [crossoverFrameDiagonal_spatialBlock,hh]
      · simp [crossoverExtensiveRadialUpdate]
      · simp [crossoverExtensiveRadialUpdate]
      · simp [crossoverExtensiveRadialUpdate]
    _ = _ := by
      simp only [Fintype.sum_sum_type,Finset.sum_const_zero,zero_add,add_zero]
      rw [sum_crossoverPhysical_sameSite]
      simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one]

end NHBandPoisson
