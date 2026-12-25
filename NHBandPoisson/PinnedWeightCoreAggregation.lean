module

public import NHBandPoisson.PaddedPathCoreSum
public import NHBandPoisson.RingPinnedWeightRotation

/-! Sum short-path pinned-weight estimates over the long open paths
and periodic reference rings. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {W L M : ℕ}

theorem sum_pinnedWeightMean_open_padded_le (hM : 0<M) (hML : M≤L) (z : ℂ)
    {C E B : ℝ} (hC : 0≤C) (hE : 0≤E) (hB : 0≤B)
    (hShort : ∀ r, M≤r → r≤3*M →
      (∑ a : Site W r, pinnedWeightMean OpenAdjacent (openMatrixLaw W r) a 2 z)≤C*W*r)
    (hBoundary : ∀ a : Site W L, a.1.val < M ∨ L≤a.1.val+M →
      pinnedWeightMean OpenAdjacent (openMatrixLaw W L) a 2 z≤B)
    (hCompare : ∀ (j : Fin (paddedPathCoreCount L M))
      (a : Site W (paddedPathCoreLength L M j.val)), M≤blockDistanceToIntervalEnds a.1 →
      ∀ hr : paddedPathCoreStart M j.val+paddedPathCoreLength L M j.val≤L,
      pinnedWeightMean OpenAdjacent (openMatrixLaw W L) (boxIntervalSiteEmbedding W (paddedPathCoreStart M j.val) hr a) 2 z≤
        pinnedWeightMean OpenAdjacent (openMatrixLaw W (paddedPathCoreLength L M j.val)) a 2 z+E) :
    (∑ a : Site W L, pinnedWeightMean OpenAdjacent (openMatrixLaw W L) a 2 z)≤
      6*(C*W)*L+(E*W)*L+2*(B*W)*M := by
  let F (b : Fin L) := ∑ α : Fin W, pinnedWeightMean OpenAdjacent (openMatrixLaw W L) (b,α) 2 z
  let G (j : Fin (paddedPathCoreCount L M)) (b : Fin (paddedPathCoreLength L M j.val)) :=
    ∑ α : Fin W, pinnedWeightMean OpenAdjacent (openMatrixLaw W (paddedPathCoreLength L M j.val)) (b,α) 2 z
  have hG j b : 0≤G j b := Finset.sum_nonneg (fun _ _ ↦ pinnedWeightMean_nonneg _ _ _ _ _)
  have hGsum (j : Fin (paddedPathCoreCount L M)) :
      (∑ k, G j k)≤(C*W)*paddedPathCoreLength L M j.val := by
    have h := hShort _ (paddedPathCoreLength_ge L M hML j) (paddedPathCoreLength_le L M j.val)
    rw [Fintype.sum_prod_type] at h
    exact h
  have hF (b : Fin L) (hb : b.val < M ∨ L≤b.val+M) : F b≤B*W := by
    refine (Finset.sum_le_sum (fun α _ ↦ hBoundary (b,α) hb)).trans_eq ?_
    simp [mul_comm]
  have hFG (b : Fin L) (hl : M≤b.val) (hr : b.val+M < L) :
      F b≤G (paddedPathCoreIndex M b) (paddedPathCoreLocalIndex hM b)+E*W := by
    let j := paddedPathCoreIndex M b
    let b' := paddedPathCoreLocalIndex hM b
    have hStart : paddedPathCoreStart M j.val+paddedPathCoreLength L M j.val≤L := by
      rw [paddedPathCoreStart_add_length]
      exact paddedPathCoreStop_le _ _ _
    have he (α : Fin W) :
        boxIntervalSiteEmbedding W (paddedPathCoreStart M j.val) hStart (b',α)=(b,α) :=
      Prod.ext (Fin.ext (paddedPathCoreLocalIndex_add hM b)) rfl
    have hCompare' (α : Fin W) := hCompare j (b',α) (paddedPathCoreLocalIndex_depth hM b hl hr) hStart
    simp only [he] at hCompare'
    refine (Finset.sum_le_sum (fun α _ ↦ hCompare' α)).trans_eq ?_
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,G,j,b']
    ring
  have h := sum_paddedPathCore_le hM hML F G (mul_nonneg hC (Nat.cast_nonneg W))
    (mul_nonneg hE (Nat.cast_nonneg W)) (mul_nonneg hB (Nat.cast_nonneg W)) hG hGsum hF hFG
  rw [Fintype.sum_prod_type]
  exact h

def middlePaddedBlock (M : ℕ) (b : Fin M) : Fin (3*M) :=
  ⟨M+b.val,by have := b.isLt; omega⟩

theorem middlePaddedBlock_injective (M : ℕ) : Function.Injective (middlePaddedBlock M) := by
  intro a b h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem middlePaddedBlock_depth (M : ℕ) (b : Fin M) :
    M≤blockDistanceToIntervalEnds (middlePaddedBlock M b) := by
  have := b.isLt
  unfold blockDistanceToIntervalEnds middlePaddedBlock
  simp only
  omega

theorem ae_sum_pinnedWeightMean_ring_middle_le (hW : 0<W) (hL : 4≤L) (hM : 0<M) (hR : 0+3*M≤L)
    {δ C E : ℝ}
    (hShort : ∀ᵐ z : ℂ ∂volume, z∈bulk δ →
      (∑ a : Site W (3*M), pinnedWeightMean OpenAdjacent (openMatrixLaw W (3*M)) a 2 z)≤C*W*(3*M:ℕ))
    (hCompare : ∀ᵐ z : ℂ ∂volume, z∈bulk δ → ∀ a : Site W (3*M), M≤blockDistanceToIntervalEnds a.1 →
      pinnedWeightMean Adjacent (matrixLaw W L) (boxIntervalSiteEmbedding W 0 hR a) 2 z≤
        pinnedWeightMean OpenAdjacent (openMatrixLaw W (3*M)) a 2 z+E) :
    ∀ᵐ z : ℂ ∂volume, z∈bulk δ →
      (∑ a : Site W L, pinnedWeightMean Adjacent (matrixLaw W L) a 2 z)≤(3*C+E)*W*L := by
  letI : NeZero L := ⟨by omega⟩
  filter_upwards [ae_pinnedWeightMean_ring_eq_zero_block hW hL 2,hShort,hCompare] with z hSym hS hC
  intro hz
  let F (α : Fin W) := pinnedWeightMean Adjacent (matrixLaw W L) (0,α) 2 z
  let G (a : Site W (3*M)) := pinnedWeightMean OpenAdjacent (openMatrixLaw W (3*M)) a 2 z
  let e (a : Site W M) : Site W (3*M) := (middlePaddedBlock M a.1,a.2)
  have he : Function.Injective e := by
    intro a b h
    exact Prod.ext (middlePaddedBlock_injective M (congrArg Prod.fst h)) (congrArg (fun p : Site W (3*M) ↦ p.2) h)
  have hPt (a : Site W M) : F a.2≤G (e a)+E := by
    have h := hC hz (e a) (middlePaddedBlock_depth M a.1)
    rw [hSym (boxIntervalSiteEmbedding W 0 hR (e a))] at h
    exact h
  have hWidth : (∑ a : Site W M, G (e a))≤∑ a, G a := by
    rw [← Finset.sum_image he.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ pinnedWeightMean_nonneg _ _ _ _ _)
  have hSum := Finset.sum_le_sum (fun a (_ : a∈Finset.univ) ↦ hPt a)
  rw [Fintype.sum_prod_type] at hSum
  have hLhs : (∑ _ : Fin M, ∑ α : Fin W, F α)=M*(∑ α : Fin W, F α) := by simp [nsmul_eq_mul]
  rw [hLhs,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,card_site,nsmul_eq_mul] at hSum
  have hB : (∑ α : Fin W, F α)≤(3*C+E)*W := by
    apply le_of_mul_le_mul_left _ (by exact_mod_cast hM : (0:ℝ)<M)
    exact hSum.trans (by
      push_cast
      have haux : (∑ x, G (e x))≤C*W*(3*M:ℕ) := hWidth.trans (hS hz)
      push_cast at haux
      linarith only [haux])
  rw [Fintype.sum_prod_type]
  simp only [hSym]
  change (∑ _ : Fin L, ∑ α : Fin W, F α)≤_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg L)).trans_eq (by ring)

end NHBandPoisson
