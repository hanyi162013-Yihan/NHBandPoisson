module

public import NHBandPoisson.PinnedRingGibbsBridgePathLimit

/-! The interpolated zero-sum prefix path is affine between adjacent sites
and has the same range as its values at the ring vertices. -/

@[expose] public noncomputable section

open Set WithLp
open scoped BigOperators Topology

namespace NHBandPoisson

theorem ringIncrementPathReadout_apply {ℓ : ℕ} (c : ℝ) (y : RingIncrements ℓ)
    (t : unitInterval) :
    ringIncrementPathReadout ℓ c y t = c*∑ i, y.val i*quadraticRingPrefixWeight ℓ t i := by
  rw [ringIncrementPathReadout,quadraticRingInterpolatedPath_apply]
  simp only [quadraticRingCenteredPrefixWeight,mul_sub,Finset.sum_sub_distrib,
    ← Finset.sum_mul]
  change _ - c*((∑ i, y.val i)*(t:ℝ)) = _
  rw [y.property,zero_mul,mul_zero,sub_zero]

theorem ringIncrementPathReadout_at_site {ℓ : ℕ} (c : ℝ) (y : RingIncrements ℓ) (j : Fin ℓ) :
    ringIncrementPathReadout ℓ c y (quadraticRingSiteTime j) = c*∑ i ∈ prefixBonds j, y.val i := by
  rw [ringIncrementPathReadout,quadraticRingInterpolatedPath_at_site]
  unfold quadraticRingPrefix quadraticRingCenteredIncrement
  have hSum : (∑ i : Fin ℓ, (WithLp.toLp 2 y.val : EuclideanSpace ℝ (Fin ℓ)).ofLp i) = 0 :=
    y.property
  simp only [hSum,zero_div,sub_zero]

theorem ringIncrementPathReadout_zero {ℓ : ℕ} (c : ℝ) (y : RingIncrements ℓ) :
    ringIncrementPathReadout ℓ c y 0 = 0 := by
  rw [ringIncrementPathReadout_apply]
  have h (i : Fin ℓ) : quadraticRingPrefixWeight ℓ (0:unitInterval) i = 0 := by
    change min 1 (max 0 ((ℓ:ℝ)*0-(i.val:ℝ))) = 0
    rw [mul_zero,zero_sub,max_eq_left (neg_nonpos.mpr (Nat.cast_nonneg _)),min_eq_right zero_le_one]
  simp only [h,mul_zero,Finset.sum_const_zero]

theorem ringIncrementPathReadout_one {ℓ : ℕ} (c : ℝ) (y : RingIncrements ℓ) :
    ringIncrementPathReadout ℓ c y 1 = 0 := by
  rw [ringIncrementPathReadout_apply]
  have h (i : Fin ℓ) : quadraticRingPrefixWeight ℓ (1:unitInterval) i = 1 := by
    have hℝ : (i.val:ℝ)+1 ≤ (ℓ:ℝ) := by exact_mod_cast i.isLt
    change min 1 (max 0 ((ℓ:ℝ)*1-(i.val:ℝ))) = 1
    rw [mul_one,min_eq_left]
    exact (by linarith : 1 ≤ (ℓ:ℝ)-(i.val:ℝ)).trans (le_max_right _ _)
  simp only [h,mul_one]
  change c*(∑ i, y.val i) = 0
  rw [y.property,mul_zero]

theorem quadraticRingLowerSite_cell (ℓ : ℕ) (hℓ : 0 < ℓ) (t : unitInterval) :
    ((quadraticRingLowerSite ℓ hℓ t).val:ℝ) ≤ (ℓ:ℝ)*(t:ℝ) ∧
      (ℓ:ℝ)*(t:ℝ) ≤ ((quadraticRingLowerSite ℓ hℓ t).val:ℝ)+1 := by
  let x := (ℓ:ℝ)*(t:ℝ)
  let k := ⌊x⌋₊
  have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) t.property.1
  change ((min k (ℓ-1):ℕ):ℝ) ≤ x ∧ x ≤ ((min k (ℓ-1):ℕ):ℝ)+1
  refine ⟨((Nat.cast_le (α:=ℝ)).mpr (min_le_left _ _)).trans (Nat.floor_le hx),?_⟩
  rcases le_or_gt k (ℓ-1) with h | h
  · rw [min_eq_left h]
    exact (Nat.lt_floor_add_one x).le
  · rw [min_eq_right h.le]
    have he : ((ℓ-1:ℕ):ℝ)+1 = (ℓ:ℝ) := by
      exact_mod_cast (by omega : ℓ-1+1 = ℓ)
    rw [he]
    exact (mul_le_mul_of_nonneg_left t.property.2 (Nat.cast_nonneg _)).trans_eq (mul_one _)

theorem ringIncrementPathReadout_cell {ℓ : ℕ} (c : ℝ) (y : RingIncrements ℓ)
    (t : unitInterval) (j : Fin ℓ) (hlo : (j.val:ℝ) ≤ (ℓ:ℝ)*(t:ℝ))
    (hhi : (ℓ:ℝ)*(t:ℝ) ≤ (j.val:ℝ)+1) :
    ringIncrementPathReadout ℓ c y t =
      c*((∑ i ∈ prefixBonds j, y.val i)+((ℓ:ℝ)*(t:ℝ)-(j.val:ℝ))*y.val j) := by
  let a := (ℓ:ℝ)*(t:ℝ)-(j.val:ℝ)
  have ha₀ : 0 ≤ a := sub_nonneg.mpr hlo
  have ha₁ : a ≤ 1 := by unfold a; linarith
  have hW (i : Fin ℓ) : quadraticRingPrefixWeight ℓ t i =
      (if i ∈ prefixBonds j then 1 else 0)+(if i = j then a else 0) := by
    have hSet : i ∈ prefixBonds j ↔ i.val < j.val := by
      simp only [prefixBonds,Finset.mem_filter,Finset.mem_univ,true_and]
    simp only [hSet]
    unfold quadraticRingPrefixWeight
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · have hj : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast hij
      have hDiff : 1 ≤ (ℓ:ℝ)*(t:ℝ)-(i.val:ℝ) := by linarith
      have hne : i ≠ j := fun e ↦ (ne_of_lt hij) (congrArg Fin.val e)
      rw [ite_eq_left hij,ite_eq_right hne,add_zero,max_eq_right (zero_le_one.trans hDiff),min_eq_left hDiff]
    · have he : i = j := Fin.ext hij
      subst i
      rw [ite_eq_right (lt_irrefl _),ite_eq_left rfl,zero_add,max_eq_right ha₀,min_eq_right ha₁]
    · have hj : (j.val:ℝ)+1 ≤ (i.val:ℝ) := by exact_mod_cast hij
      have hDiff : (ℓ:ℝ)*(t:ℝ)-(i.val:ℝ) ≤ 0 := by linarith
      have hne : i ≠ j := fun e ↦ (ne_of_gt hij) (congrArg Fin.val e)
      rw [ite_eq_right (not_lt_of_gt hij),ite_eq_right hne,zero_add,max_eq_left hDiff,min_eq_right zero_le_one]
  rw [ringIncrementPathReadout_apply]
  simp_rw [hW,mul_add,Finset.sum_add_distrib,mul_ite,mul_one,mul_zero]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hFilter : (∑ i : Fin ℓ, if i ∈ prefixBonds j then y.val i else 0) =
      ∑ i ∈ prefixBonds j, y.val i := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp
  rw [hFilter]
  dsimp only [a]
  ring

theorem exists_ringIncrementPathReadout_cell {ℓ : ℕ} (hℓ : 0 < ℓ) (c : ℝ)
    (y : RingIncrements ℓ) (t : unitInterval) :
    ∃ (j k : Fin ℓ) (θ : ℝ), 0 ≤ θ ∧ θ ≤ 1 ∧
      ringIncrementPathReadout ℓ c y t =
        (1-θ)*ringIncrementPathReadout ℓ c y (quadraticRingSiteTime j)+
          θ*ringIncrementPathReadout ℓ c y (quadraticRingSiteTime k) := by
  let j := quadraticRingLowerSite ℓ hℓ t
  let θ := (ℓ:ℝ)*(t:ℝ)-(j.val:ℝ)
  obtain ⟨hlo,hhi⟩ := quadraticRingLowerSite_cell ℓ hℓ t
  have hθ₀ : 0 ≤ θ := sub_nonneg.mpr hlo
  have hθ₁ : θ ≤ 1 := by unfold θ; linarith
  have hj : j ∉ prefixBonds j := by simp [prefixBonds]
  by_cases hNext : j.val+1 < ℓ
  · let k : Fin ℓ := ⟨j.val+1,hNext⟩
    have hPrefix : prefixBonds k = insert j (prefixBonds j) := by
      ext i
      simp only [prefixBonds,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
      change i.val < j.val+1 ↔ i = j ∨ i.val < j.val
      rw [← Fin.val_inj]
      omega
    refine ⟨j,k,θ,hθ₀,hθ₁,?_⟩
    rw [ringIncrementPathReadout_cell c y t j hlo hhi,
      ringIncrementPathReadout_at_site,ringIncrementPathReadout_at_site,hPrefix,Finset.sum_insert hj]
    change c*((∑ i ∈ prefixBonds j, y.val i)+θ*y.val j) =
      (1-θ)*(c*∑ i ∈ prefixBonds j, y.val i)+θ*(c*(y.val j+∑ i ∈ prefixBonds j, y.val i))
    ring
  · let k : Fin ℓ := ⟨0,hℓ⟩
    have hPrefix : insert j (prefixBonds j) = Finset.univ := by
      ext i
      simp only [prefixBonds,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,iff_true]
      rw [← Fin.val_inj]
      have hi := i.isLt
      omega
    have hy : y.val j+(∑ i ∈ prefixBonds j, y.val i) = 0 := by
      rw [← Finset.sum_insert hj,hPrefix,y.property]
    have hk : prefixBonds k = ∅ := by ext i; simp [prefixBonds,k]
    refine ⟨j,k,θ,hθ₀,hθ₁,?_⟩
    rw [ringIncrementPathReadout_cell c y t j hlo hhi,
      ringIncrementPathReadout_at_site,ringIncrementPathReadout_at_site,hk,Finset.sum_empty,mul_zero,mul_zero,add_zero]
    change c*((∑ i ∈ prefixBonds j, y.val i)+θ*y.val j) = (1-θ)*(c*∑ i ∈ prefixBonds j, y.val i)
    rw [show y.val j = -(∑ i ∈ prefixBonds j, y.val i) by linarith only [hy]]
    ring

end NHBandPoisson
