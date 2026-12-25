module

public import NHBandPoisson.CrossoverPhysicalIdealLimit
public import NHBandPoisson.CrossoverPhysicalIncomingResponse

/-! The bounded physical weights give a dimension-free squared
Hilbert–Schmidt bound, and the diagonal strip has a further inverse-length factor. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped Topology BigOperators

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "N" => P⊕P
local notation "J" => Fin (l+1)
local notation "I" => J×P
local notation "H" => Matrix P P ℂ
local notation "A" => Matrix (I⊕I) (I⊕I) ℂ
local notation "HS" => ginibreComplexFrobeniusSq
local notation "RS" => crossoverRectangularFrobeniusSq

theorem crossoverRectangularFrobeniusSq_le_card_mul {Row Col : Type*} [Fintype Row] [Fintype Col]
    (M : Matrix Row Col ℂ) {b : ℝ} (h : ∀ i j,‖M i j‖≤b) :
    RS M≤(Fintype.card Row:ℝ)*(Fintype.card Col:ℝ)*b^2 := by
  unfold crossoverRectangularFrobeniusSq
  calc
    _ ≤ ∑ _j : Col,∑ _i : Row,b^2 := Finset.sum_le_sum fun j _ ↦
      Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

theorem ginibreComplexFrobeniusSq_fromBlocks {Row Col : Type*} [Fintype Row] [Fintype Col]
    (B : Matrix Row Row ℂ) (C : Matrix Row Col ℂ) (D : Matrix Col Row ℂ) (E : Matrix Col Col ℂ) :
    HS (Matrix.fromBlocks B C D E)=HS B+RS C+RS D+HS E := by
  simp only [ginibreComplexFrobeniusSq,crossoverRectangularFrobeniusSq,Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
    Finset.sum_add_distrib]
  abel

private theorem norm_sq_crossoverFrameNormalScale (l : ℕ) :
    ‖ginibreRingFrameNormalScale l‖^2=((l+1:ℝ)⁻¹) := by
  rw [← norm_pow,ginibreRingFrameNormalScale_sq,Complex.norm_real,Real.norm_of_nonneg (by positivity),one_div]

theorem ginibreComplexFrobeniusSq_crossoverIdealBalancedPhysical_le
    (K : A) (P₀ Q₀ : J→H) {b : ℝ} (hb : 0≤b)
    (hP : ∀ i p q,‖P₀ i p q‖≤b) (hQ : ∀ i p q,‖Q₀ i p q‖≤b) :
    HS (crossoverIdealBalancedPhysical K P₀ Q₀)≤
      (Fintype.card N:ℝ)^2*(2+b^2)+HS K := by
  let c := ginibreRingFrameNormalScale l
  let U := crossoverBalancedPhysicalOutput P₀ Q₀
  let V : Matrix (I⊕I) N ℂ := c • crossoverBalancedCutColumns
  have hNormal (i j : N) : ‖(-(1:Matrix N N ℂ)) i j‖≤1 := by
    by_cases h : i=j <;> simp [h,Matrix.one_apply]
  have hU (i : N) (j : I⊕I) : ‖U i j‖≤‖c‖*b := by
    rcases i with i|i <;> rcases j with ⟨j,p⟩|⟨j,p⟩
    · simp only [U,c,crossoverBalancedPhysicalOutput,Matrix.smul_apply,smul_eq_mul,Matrix.fromBlocks_apply₁₁,
        crossoverBlockCausalOuterRight,norm_mul]
      exact mul_le_mul_of_nonneg_left (hP j i p) (norm_nonneg _)
    · simp only [U,c,crossoverBalancedPhysicalOutput,Matrix.smul_apply,smul_eq_mul,Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply,mul_zero,norm_zero]
      positivity
    · simp only [U,c,crossoverBalancedPhysicalOutput,Matrix.smul_apply,smul_eq_mul,Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply,mul_zero,norm_zero]
      positivity
    · simp only [U,c,crossoverBalancedPhysicalOutput,Matrix.smul_apply,smul_eq_mul,Matrix.fromBlocks_apply₂₂,
        crossoverBlockCausalOuterRight,norm_mul]
      exact mul_le_mul_of_nonneg_left (hQ j i p) (norm_nonneg _)
  have hV (i : I⊕I) (j : N) : ‖V i j‖≤‖c‖ := by
    rcases i with ⟨i,p⟩|⟨i,p⟩ <;> rcases j with j|j <;>
      simp only [V,crossoverBalancedCutColumns,Matrix.smul_apply,smul_eq_mul,
        Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
        crossoverBlockCausalOuterLeft,Matrix.zero_apply,mul_zero,norm_zero,norm_mul]
    · by_cases h : p=j <;> simp [h,Matrix.one_apply]
    · exact norm_nonneg _
    · exact norm_nonneg _
    · by_cases h : p=j <;> simp [h,Matrix.one_apply]
  have hDim : (Fintype.card (I⊕I):ℝ)=(l+1:ℝ)*(Fintype.card N:ℝ) := by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    ring
  have hMul : (l+1:ℝ) * ‖c‖^2=1 := by
    rw [norm_sq_crossoverFrameNormalScale]
    exact mul_inv_cancel₀ (by positivity)
  change HS (Matrix.fromBlocks (-(1:Matrix N N ℂ)) U V K)≤_
  rw [ginibreComplexFrobeniusSq_fromBlocks]
  have h₁ := crossoverRectangularFrobeniusSq_le_card_mul _ hNormal
  have h₂ := crossoverRectangularFrobeniusSq_le_card_mul _ hU
  have h₃ := crossoverRectangularFrobeniusSq_le_card_mul _ hV
  change HS (-(1:Matrix N N ℂ))≤_ at h₁
  rw [hDim,mul_pow] at h₂
  rw [hDim] at h₃
  calc
    _ ≤ (Fintype.card N:ℝ)*(Fintype.card N:ℝ)*1^2+
          (Fintype.card N:ℝ)*((l+1:ℝ)*(Fintype.card N:ℝ))*(‖c‖^2*b^2)+
          ((l+1:ℝ)*(Fintype.card N:ℝ))*(Fintype.card N:ℝ)*‖c‖^2+HS K :=
      add_le_add (add_le_add (add_le_add h₁ h₂) h₃) le_rfl
    _ = _ := by
      calc
        _ = (Fintype.card N:ℝ)^2*(1+((l+1:ℝ)*‖c‖^2)*(1+b^2))+HS K := by ring
        _ = _ := by rw [hMul]; ring

theorem sum_crossoverPhysical_sameSite {Site Flavor : Type*}
    [Fintype Site] [DecidableEq Site] [Fintype Flavor] (d : ℝ) :
    (∑ j : Site×Flavor,∑ i : Site×Flavor,if i.1=j.1 then d else 0)=
      (Fintype.card Site:ℝ)*(Fintype.card Flavor:ℝ)^2*d := by
  have h (j : Site×Flavor) :
      (∑ i : Site×Flavor,if i.1=j.1 then d else 0)=(Fintype.card Flavor:ℝ)*d := by
    rw [Fintype.sum_prod_type]
    have h' (i : Site) : (∑ _p : Flavor,if i=j.1 then d else 0)=
        if i=j.1 then (Fintype.card Flavor:ℝ)*d else 0 := by
      by_cases e : i=j.1 <;> simp [e,Finset.sum_const,nsmul_eq_mul]
    simp_rw [h']
    simp
  simp_rw [h]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
  ring

theorem ginibreComplexFrobeniusSq_crossoverBalancedCausalDiagonal_le
    (X : H) (P₀ : J→H) (c : ℂ) {b : ℝ}
    (hB : ∀ i p q,‖(Xᴴ*P₀ i) p q‖≤b) :
    HS (crossoverBalancedCausalDiagonal X P₀ c)≤
      (l+1:ℝ)*(Fintype.card P:ℝ)^2*(‖c‖*b)^2 := by
  let T := crossoverBlockCausalOuterDiagonal (fun _ : J ↦ (1:H)) (fun j ↦ c • (Xᴴ*P₀ j))
  change HS (Matrix.fromBlocks (0:Matrix I I ℂ) 0 T 0)≤_
  rw [ginibreComplexFrobeniusSq_fromBlocks]
  simp only [ginibreComplexFrobeniusSq,crossoverRectangularFrobeniusSq,Matrix.zero_apply,norm_zero,
    zero_pow (by decide : 2≠0),Finset.sum_const_zero,add_zero,zero_add]
  calc
    _ ≤ ∑ j : I,∑ i : I, if i.1=j.1 then (‖c‖*b)^2 else 0 := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro i _
      by_cases h : i.1=j.1
      · simp only [h,ite_true,T,crossoverBlockCausalOuterDiagonal,Matrix.one_mul,
          Matrix.smul_apply,smul_eq_mul,norm_mul]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hB j.1 i.2 j.2) (norm_nonneg _)) 2
      · simp [h,T,crossoverBlockCausalOuterDiagonal]
    _ = _ := by
      rw [sum_crossoverPhysical_sameSite]
      simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one]

end NHBandPoisson
