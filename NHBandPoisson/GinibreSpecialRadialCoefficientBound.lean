module

public import NHBandPoisson.GinibreSpecialRadialExpansion
public import NHBandPoisson.GinibreSpecialFlavorEnvelope

/-! The column expansion has only exponentially many coefficients, each controlled by its Gram trace. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder

namespace NHBandPoisson

variable {L k m : ℕ}
local notation "J" => Fin L
local notation "F" => Fin k
local notation "T" => Fin m
local notation "M" => Matrix F F ℂ
local notation "A" => Matrix T T ℂ
local notation "S" => GinibreDualityFlavorIndex m k
local notation "K" => J × (F × F)
local notation "G" => S ⊕ K

private theorem ginibreSpecialRadialChoiceColumn_norm_sq_sum_le
    (P : J → Matrix T F ℂ) (Y : J → M) (hY : ∀ i a b, ‖Y i a b‖≤1)
    (j : K) (c : Option (F × F)) :
    ∑ r : G, ‖ginibreSpecialRadialChoiceColumn P Y j c r‖^2 ≤
      1+∑ p : T, ‖P j.1 p j.2.1‖^2 := by
  classical
  rcases c with _ | ⟨a,b⟩
  · simp only [ginibreSpecialRadialChoiceColumn,apply_ite (fun z : ℂ ↦ ‖z‖^2),
      norm_one,norm_zero,one_pow,zero_pow (by decide : (2:ℕ) ≠ 0),Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · simp only [ginibreSpecialRadialChoiceColumn,Fintype.sum_sum_type,Fintype.sum_prod_type,
      norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),Finset.sum_const_zero,add_zero,
      apply_ite (fun z : ℂ ↦ ‖z‖^2),norm_neg,norm_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    refine (Finset.sum_le_sum (fun p _ ↦ ?_)).trans (le_add_of_nonneg_left zero_le_one)
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _) (hY _ _ _)) _

private theorem ginibreSpecialRadialRight_norm_sq_sum
    (Q : J → Matrix F T ℂ) :
    (∑ s : S, ∑ j : K, ‖ginibreSpecialRadialRight (RingHom.id ℂ) Q j s‖^2) =
      (k:ℝ)*(∑ i : J, ∑ a : F, ∑ p : T, ‖Q i a p‖^2) := by
  classical
  rw [Finset.sum_comm]
  simp only [ginibreSpecialRadialRight,Matrix.of_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,
    RingHom.id_apply,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),Finset.sum_const_zero,zero_add,
    apply_ite (fun z : ℂ ↦ ‖z‖^2),Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.mul_sum]

private theorem trace_re_ginibreSpecialRadialChoicesMatrix_le
    (D : A) (z : F → ℂ)
    (P : J → Matrix T F ℂ) (Q : J → Matrix F T ℂ) (B : J → A) (Y y : J → M)
    (θ : K → Option (F × F)) {α : ℝ}
    (hD : (Dᴴ*D).trace.re ≤ α) (hz : ∀ a, ‖z a‖ ≤ 1)
    (hB : ∀ i, (B i).PosSemidef) (hSum : ((1:A)-∑ i, B i).PosSemidef)
    (hY : ∀ i a b, ‖Y i a b‖ ≤ 1) (hy : ∀ i a b, ‖y i a b‖ ≤ 1)
    (hP : (∑ i : J, ∑ a : F, ∑ p : T, ‖P i p a‖^2) ≤ (m:ℝ))
    (hQ : (∑ i : J, ∑ a : F, ∑ p : T, ‖Q i a p‖^2) ≤ (m:ℝ)) :
    let H := ginibreSpecialRadialChoicesMatrix D z P Q B Y y θ
    (Hᴴ*H).trace.re ≤ (Fintype.card G:ℝ)*(4+(k:ℝ))+4*(k:ℝ)*α := by
  intro H
  let H₀ := ginibreFormalSpecialMatrix (RingHom.id ℂ) D z (fun _ ↦ 0) B (fun _ ↦ 0) y
  have hBase : (H₀ᴴ*H₀).trace.re ≤ (2*(m*k):ℕ)*(3+(k:ℝ))+4*(k:ℝ)*α := by
    have h := trace_re_ginibreFormalSpecialMatrix_adjoint_mul_le D z (fun _ : J ↦ (0:A)) B
      (fun _ ↦ 0) y zero_le_one hD hz (fun _ ↦ Matrix.PosSemidef.zero) hB
      (by simpa using (Matrix.PosSemidef.one : (1:A).PosSemidef)) hSum
      (fun _ _ _ ↦ by simp) hy
    norm_num at h ⊢
    exact h
  have hAux : (∑ j : K, ∑ r : G, ‖ginibreSpecialRadialChoiceColumn P Y j (θ j) r‖^2) ≤
      ((L*(k*k):ℕ):ℝ)+(k:ℝ)*(m:ℝ) := by
    calc
      _ ≤ ∑ j : K, (1+∑ p : T, ‖P j.1 p j.2.1‖^2) :=
        Finset.sum_le_sum (fun j _ ↦ ginibreSpecialRadialChoiceColumn_norm_sq_sum_le P Y hY j (θ j))
      _ = ((L*(k*k):ℕ):ℝ)+(k:ℝ)*(∑ i : J, ∑ a : F, ∑ p : T, ‖P i p a‖^2) := by
        simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
          nsmul_eq_mul,mul_one,Fintype.sum_prod_type,Finset.mul_sum]
      _ ≤ _ := by gcongr
  have hLeft : (∑ s : S, ∑ r : G, ‖H r (.inl s)‖^2) =
      (H₀ᴴ*H₀).trace.re + (k:ℝ)*(∑ i : J, ∑ a : F, ∑ p : T, ‖Q i a p‖^2) := by
    have hCol (s : S) : (∑ r : G, ‖H r (.inl s)‖^2) =
        (∑ r : S, ‖H₀ r s‖^2) + ∑ j : K, ‖ginibreSpecialRadialRight (RingHom.id ℂ) Q j s‖^2 := by
      rw [Fintype.sum_sum_type]
      simp only [H,H₀,ginibreSpecialRadialChoicesMatrix,Matrix.transpose_apply,Matrix.of_apply,
        Sum.elim_inl,ginibreSpecialRadialAugmented,Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₁,Matrix.neg_apply,norm_neg]
    simp_rw [hCol]
    rw [Finset.sum_add_distrib,ginibreSpecialRadialRight_norm_sq_sum,
      trace_re_conjTranspose_mul_eq_sum_directionLengthSq]
    congr 1
    unfold directionLengthSq
    exact Finset.sum_comm
  rw [trace_re_conjTranspose_mul_eq_sum_directionLengthSq]
  unfold directionLengthSq
  rw [Finset.sum_comm,Fintype.sum_sum_type,hLeft]
  have hR : (∑ j : K, ∑ r : G, ‖H r (.inr j)‖^2) ≤
      ((L*(k*k):ℕ):ℝ)+(k:ℝ)*(m:ℝ) := hAux
  have hCard : Fintype.card G = 2*(m*k)+L*(k*k) := by
    simp [GinibreDualityFlavorIndex,GinibreFlavorIndex,two_mul]
  rw [hCard]
  push_cast at hBase hR ⊢
  have hQ' := mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ (k:ℝ))
  nlinarith only [hBase,hR,hQ',show 0 ≤ (L:ℝ)*(k:ℝ)^2*(3+(k:ℝ)) by positivity]

/-- Each coefficient admits a dimension-exponential bound, uniform in the column choices. -/
theorem norm_det_sq_ginibreSpecialRadialChoicesMatrix_le (hk : 0 < k) (hL : 0 < L)
    (D : A) (z : F → ℂ)
    (P : J → Matrix T F ℂ) (Q : J → Matrix F T ℂ) (B : J → A) (Y y : J → M)
    (θ : K → Option (F × F)) {α : ℝ} (hα : 0 ≤ α)
    (hD : (Dᴴ*D).trace.re ≤ α) (hz : ∀ a, ‖z a‖ ≤ 1)
    (hB : ∀ i, (B i).PosSemidef) (hSum : ((1:A)-∑ i, B i).PosSemidef)
    (hY : ∀ i a b, ‖Y i a b‖ ≤ 1) (hy : ∀ i a b, ‖y i a b‖ ≤ 1)
    (hP : (∑ i : J, ∑ a : F, ∑ p : T, ‖P i p a‖^2) ≤ (m:ℝ))
    (hQ : (∑ i : J, ∑ a : F, ∑ p : T, ‖Q i a p‖^2) ≤ (m:ℝ)) :
    ‖(ginibreSpecialRadialChoicesMatrix D z P Q B Y y θ).det‖^2 ≤
      (4+(k:ℝ))^(Fintype.card G)*Real.exp (4*(k:ℝ)*α) := by
  let _ : Nonempty G := ⟨Sum.inr (⟨0,hL⟩,⟨0,hk⟩,⟨0,hk⟩)⟩
  exact norm_det_sq_le_exponential_of_gramTrace _ Fintype.card_pos (by linarith)
    (by positivity) (trace_re_ginibreSpecialRadialChoicesMatrix_le D z P Q B Y y θ hD hz hB hSum hY hy hP hQ)

end NHBandPoisson
