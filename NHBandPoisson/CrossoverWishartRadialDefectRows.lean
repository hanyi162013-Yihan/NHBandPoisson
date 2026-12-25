module

public import NHBandPoisson.CrossoverPhysicalDefectCompression
public import NHBandPoisson.CrossoverRingFrozenInverse

/-! Replacing an exceptional radius by the identity changes only its
radial rows of the ungauged augmented background. The row-circle
penalty is a polynomial in the size of each exceptional radius. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin k
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "I" => J×(F×F)
local notation "N" => Matrix (I⊕I) (I⊕I) ℂ

def crossoverWishartRadiusDefect (r : ℝ) (S : J→M) (i : J) : Prop := r<‖S i-1‖

instance (r : ℝ) (S : J→M) (i : J) : Decidable (crossoverWishartRadiusDefect r S i) :=
  inferInstanceAs (Decidable (r<‖S i-1‖))

def crossoverWishartRadiusDefectSites (r : ℝ) (S : J→M) : Finset J :=
  Finset.univ.filter (crossoverWishartRadiusDefect r S)

def crossoverWishartRadiusClip (r : ℝ) (S : J→M) (i : J) : M :=
  if crossoverWishartRadiusDefect r S i then 1 else S i

def crossoverWishartRadiusDefectRows (r : ℝ) (S : J→M) : Finset (I⊕I) :=
  ((crossoverWishartRadiusDefectSites r S).product Finset.univ).map Function.Embedding.inl

theorem norm_crossoverWishartRadiusClip_sub_one_le {r : ℝ} (hr : 0≤r) (S : J→M) (i : J) :
    ‖crossoverWishartRadiusClip r S i-1‖≤r := by
  unfold crossoverWishartRadiusClip
  split_ifs with h
  · simpa only [sub_self,norm_zero] using hr
  · exact le_of_not_gt h

theorem measurable_crossoverWishartRadiusClip (r : ℝ) :
    Measurable (crossoverWishartRadiusClip (k:=k) (l:=l) r) := by
  apply measurable_pi_iff.mpr
  intro i
  have h : MeasurableSet {S : J→M | crossoverWishartRadiusDefect r S i} :=
    measurableSet_lt measurable_const ((measurable_pi_apply i).sub_const _).norm
  exact measurable_const.ite h (measurable_pi_apply i)

theorem crossoverWishartRadius_ungauged_background_sub (g h R S : J→M) (Y : J→U) (a : ℂ) :
    ginibreRingUngaugedAugmented g h R Y a-ginibreRingUngaugedAugmented g h S Y a =
      Matrix.fromBlocks (ginibreRingFlavorDiagonal (fun i ↦ (R i-S i)*(Y i).val))
        (0:Matrix I I ℂ) 0 0 := by
  have hf : ginibreRingFlavorDiagonal (fun i ↦ R i*(Y i).val)-
      ginibreRingFlavorDiagonal (fun i ↦ S i*(Y i).val)=
      ginibreRingFlavorDiagonal (fun i ↦ (R i-S i)*(Y i).val) := by
    ext ⟨i,c,d⟩ ⟨j,e,f⟩
    simp only [ginibreRingFlavorDiagonal,ginibreRingFlavorBlocks,Matrix.sub_apply,Matrix.sub_mul,Matrix.ite_apply,
      Matrix.zero_apply]
    split_ifs <;> simp only [sub_self]
  unfold ginibreRingUngaugedAugmented ginibreScalarAugmentedOperator
  ext (i|i) (j|j) <;>
    simp only [Matrix.sub_apply,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,sub_self]
  exact congrArg (fun A : Matrix I I ℂ ↦ A i j) hf

theorem crossoverWishartRadius_ungauged_defectRow_support
    (g h S R : J→M) (Y : J→U) (a : ℂ) (r : ℝ) :
    let F₀ := crossoverWishartRadiusDefectRows r S
    let E := ginibreRingUngaugedAugmented g h (fun i ↦ S i-R i) Y a-
      ginibreRingUngaugedAugmented g h (fun i ↦ crossoverWishartRadiusClip r S i-R i) Y a
    (∀ i∉F₀,∀ j,E i j=0) := by
  intro F₀ E i hi j
  rw [show E=ginibreRingUngaugedAugmented g h (fun i ↦ S i-R i) Y a-
    ginibreRingUngaugedAugmented g h (fun i ↦ crossoverWishartRadiusClip r S i-R i) Y a from rfl,
    crossoverWishartRadius_ungauged_background_sub]
  rcases i with ⟨i,c,d⟩|i <;> cases j <;>
    simp only [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply]
  have hm : ¬crossoverWishartRadiusDefect r S i := by
    intro h
    apply hi
    apply Finset.mem_map.mpr
    exact ⟨(i,c,d),Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,Finset.mem_univ _⟩,rfl⟩
  simp only [ginibreRingFlavorDiagonal,ginibreRingFlavorBlocks,Matrix.ite_apply,crossoverWishartRadiusClip,ite_eq_right hm,
    sub_self,Matrix.zero_mul,Matrix.zero_apply,ite_self]

theorem sum_norm_crossoverWishartRadius_ungauged_defectRow_le [Nonempty F]
    (g h S R : J→M) (Y : J→U) (a : ℂ) (r : ℝ) {i : J}
    (hi : crossoverWishartRadiusDefect r S i) (v : F×F) :
    let E := ginibreRingUngaugedAugmented g h (fun i ↦ S i-R i) Y a-
      ginibreRingUngaugedAugmented g h (fun i ↦ crossoverWishartRadiusClip r S i-R i) Y a
    (∑ j,‖E (.inl (i,v)) j‖)≤(Fintype.card I:ℝ)*(1+‖S i‖) := by
  intro E
  unfold E
  rw [crossoverWishartRadius_ungauged_background_sub,Fintype.sum_sum_type]
  simp only [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.zero_apply,norm_zero,
    Finset.sum_const_zero,add_zero]
  have hNorm : ‖((S i-1)*(Y i).val)‖≤1+‖S i‖ := by
    rw [CStarRing.norm_mul_coe_unitary]
    exact (norm_sub_le (S i) 1).trans_eq (by rw [norm_one,add_comm])
  calc
    _ ≤ ∑ _ : I, (1+‖S i‖) := by
      apply Finset.sum_le_sum
      rintro ⟨j,c,d⟩ _
      simp only [ginibreRingFlavorDiagonal,ginibreRingFlavorBlocks,Matrix.ite_apply,Matrix.zero_apply]
      split_ifs
      · simpa only [crossoverWishartRadiusClip,ite_eq_left hi,sub_sub_sub_cancel_right] using
          (norm_entry_le_ginibreL2OperatorNorm ((S i-1)*(Y i).val) v.2 d).trans hNorm
      · simpa only [Matrix.zero_apply,norm_zero] using add_nonneg zero_le_one (norm_nonneg (S i))
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

set_option maxHeartbeats 3500000 in
theorem crossoverWishartRadius_ungauged_defectPoleProduct_le (hk : 0<k)
    (g h S R : J→M) (Y : J→U) (a : ℂ) (r : ℝ) {C : ℝ} (hC : 0<C) :
    let F₀ := crossoverWishartRadiusDefectRows r S
    let E := ginibreRingUngaugedAugmented g h (fun i ↦ S i-R i) Y a-
      ginibreRingUngaugedAugmented g h (fun i ↦ crossoverWishartRadiusClip r S i-R i) Y a
    let b := (2+4*C*(k:ℝ)^4)*(1+(l+1:ℝ))^2
    2^F₀.card*(∏ i∈F₀, (1+(crossoverDefectRowRadius C F₀ E i)⁻¹))≤
      ∏ i∈crossoverWishartRadiusDefectSites r S,(b*(1+‖S i‖))^(k*k) := by
  intro F₀ E b
  let _ : Nonempty F := ⟨⟨0,hk⟩⟩
  let D := crossoverWishartRadiusDefectSites r S
  have hk₁ : 1≤(k:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk)
  have hK : 1≤(k:ℝ)^2 := one_le_pow₀ hk₁
  have hL : 0≤(l+1:ℝ) := by positivity
  have hD : (D.card:ℝ)≤(l+1:ℝ) := by
    exact_mod_cast ((Finset.card_le_univ D).trans_eq (Fintype.card_fin (l+1)))
  have hF : (F₀.card:ℝ)≤(l+1:ℝ)*(k:ℝ)^2 := by
    change (((D.product (Finset.univ : Finset (F×F))).map Function.Embedding.inl).card:ℝ)≤_
    have hCard : (D.product (Finset.univ : Finset (F×F))).card =
        D.card*(Finset.univ : Finset (F×F)).card := Finset.card_product _ _
    rw [Finset.card_map,hCard,Finset.card_univ,Nat.cast_mul,Fintype.card_prod,
      Fintype.card_fin,Nat.cast_mul,← pow_two]
    exact mul_le_mul_of_nonneg_right hD (sq_nonneg _)
  let N₀ := (1+(l+1:ℝ))*(k:ℝ)^2
  have hN : 1≤N₀ := by unfold N₀; nlinarith only [hK,hL,mul_nonneg hL (sq_nonneg (k:ℝ))]
  have hn : max (F₀.card:ℝ) 1≤N₀ := max_le ((hF).trans (by unfold N₀; nlinarith only [sq_nonneg (k:ℝ)])) hN
  have hPoint (i : J) (v : F×F) (hi : i∈D) :
      2*(1+(crossoverDefectRowRadius C F₀ E (.inl (i,v)))⁻¹)≤b*(1+‖S i‖) := by
    have hDef : crossoverWishartRadiusDefect r S i := (Finset.mem_filter.mp hi).2
    have hRow := sum_norm_crossoverWishartRadius_ungauged_defectRow_le g h S R Y a r hDef v
    change (∑ j,‖E (.inl (i,v)) j‖)≤_ at hRow
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_succ,Fintype.card_fin,← pow_two] at hRow
    let t := (l+1:ℝ)*(k:ℝ)^2
    let z := 1+‖S i‖
    have hz : 1≤z := le_add_of_nonneg_right (norm_nonneg _)
    have hP : 1+∑ j,‖E (.inl (i,v)) j‖≤N₀*z := by
      have ht : 1+t≤N₀ := by unfold t N₀; linarith only [hK]
      exact (add_le_add le_rfl hRow).trans
        ((by unfold z; nlinarith only [norm_nonneg (S i)] :
          1+t*z≤(1+t)*z).trans (mul_le_mul_of_nonneg_right ht (zero_le_one.trans hz)))
    have hRad : (crossoverDefectRowRadius C F₀ E (.inl (i,v)))⁻¹=
        ((2*C)*max (F₀.card:ℝ) 1)*(1+∑ j,‖E (.inl (i,v)) j‖) := by
      unfold crossoverDefectRowRadius
      rw [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv,inv_inv,mul_comm]
    rw [hRad]
    have hN₀ : 0≤N₀ := zero_le_one.trans hN
    have hProd := mul_le_mul (mul_le_mul_of_nonneg_left hn (by positivity : 0≤2*C)) hP
      (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (mul_nonneg (by positivity) hN₀)
    have hOne : 1≤(1+(l+1:ℝ))^2*z := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by linarith only [hL])) hz
    change _≤b*z
    unfold b N₀ at *
    nlinarith only [hProd,hOne]
  calc
    _ = ∏ i∈F₀,2*(1+(crossoverDefectRowRadius C F₀ E i)⁻¹) := by
      rw [Finset.prod_mul_distrib,Finset.prod_const]
    _ = ∏ i∈D, ∏ v : F×F,2*(1+(crossoverDefectRowRadius C F₀ E (.inl (i,v)))⁻¹) := by
      change (∏ i∈(D.product Finset.univ).map Function.Embedding.inl,_) = _
      rw [Finset.prod_map]
      exact Finset.prod_product D (Finset.univ : Finset (F×F))
        (fun v ↦ 2*(1+(crossoverDefectRowRadius C F₀ E (.inl v))⁻¹))
    _ ≤ _ := by
      apply Finset.prod_le_prod₀ (fun i _ ↦ Finset.prod_nonneg fun v _ ↦
        mul_nonneg two_pos.le (add_nonneg zero_le_one
          (inv_nonneg.mpr (crossoverDefectRowRadius_pos hC F₀ E (.inl (i,v))).le)))
      intro i hi
      calc
        _ ≤ ∏ _ : F×F,b*(1+‖S i‖) :=
          Finset.prod_le_prod₀ (fun v _ ↦ mul_nonneg two_pos.le (add_nonneg zero_le_one
            (inv_nonneg.mpr (crossoverDefectRowRadius_pos hC F₀ E (.inl (i,v))).le)))
            (fun v _ ↦ hPoint i v hi)
        _ = _ := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin]

end NHBandPoisson
