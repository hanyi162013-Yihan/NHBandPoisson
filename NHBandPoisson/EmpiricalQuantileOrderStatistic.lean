module

public import NHBandPoisson.UnitIntervalGeneralizedInverse
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.Order.Floor.Semiring

/-! The generalized inverse of the strict empirical count on a
segment is the normalized order statistic at rank ceil(Nu). -/

@[expose] public noncomputable section

open Set

namespace NHBandPoisson

private theorem card_filter_lt_orderEmbOfFin {α : Type*} [LinearOrder α]
    (S : Finset α) (i : Fin S.card) :
    (S.filter (fun x ↦ x < S.orderEmbOfFin rfl i)).card = i.val := by
  let e := S.orderEmbOfFin rfl
  have hRange : range e = (S : Set α) := S.range_orderEmbOfFin rfl
  have hEq : S.filter (fun x ↦ x < e i) = (Finset.Iio i).map e.toEmbedding := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_map,Finset.mem_Iio]
    constructor
    · rintro ⟨hx,hlt⟩
      obtain ⟨j,rfl⟩ := (show x ∈ range e by rwa [hRange])
      exact ⟨j,e.lt_iff_lt.mp hlt,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨S.orderEmbOfFin_mem rfl j,e.lt_iff_lt.mpr hj⟩
  rw [hEq,Finset.card_map,Fin.card_Iio]

private theorem succ_le_card_filter_lt_of_orderEmbOfFin_lt {α : Type*} [LinearOrder α]
    (S : Finset α) (i : Fin S.card) {y : α} (hy : S.orderEmbOfFin rfl i < y) :
    i.val+1 ≤ (S.filter (fun x ↦ x < y)).card := by
  let e := S.orderEmbOfFin rfl
  let T := (Finset.Iic i).map e.toEmbedding
  have hT : T ⊆ S.filter (fun x ↦ x < y) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_filter.mpr ⟨S.orderEmbOfFin_mem rfl j,
      (e.monotone (Finset.mem_Iic.mp hj)).trans_lt hy⟩
  simpa only [T,Finset.card_map,Fin.card_Iic] using Finset.card_le_card hT

theorem unitIntervalGeneralizedInverse_zero (F : unitInterval → unitInterval) :
    unitIntervalGeneralizedInverse F 0 = 0 :=
  le_antisymm (unitIntervalGeneralizedInverse_le ((F 0).2.1)) ((unitIntervalGeneralizedInverse F 0).2.1)

theorem unitIntervalGeneralizedInverse_id (u : unitInterval) :
    unitIntervalGeneralizedInverse id u = u :=
  le_antisymm (unitIntervalGeneralizedInverse_le (F:=id) (t:=u) le_rfl)
    (le_unitIntervalFirstOf fun _ h ↦ h)

theorem coe_unitIntervalGeneralizedInverse_eq_orderEmbOfFin
    {r : ℝ} (hr : 0 < r) (S : Finset ℝ) (hS : (S : Set ℝ) ⊆ Icc 0 r)
    (F : unitInterval → unitInterval) (hF : Monotone F)
    (hCount : ∀ t : unitInterval, (F t:ℝ) =
      ((S.filter (fun x ↦ x < (t:ℝ)*r)).card:ℝ)/(S.card:ℝ))
    (i : Fin S.card) (u : unitInterval)
    (hu₀ : (i.val:ℝ)/(S.card:ℝ) < (u:ℝ)) (hu₁ : (u:ℝ) ≤ ((i.val:ℝ)+1)/(S.card:ℝ)) :
    (unitIntervalGeneralizedInverse F u:ℝ) = S.orderEmbOfFin rfl i/r := by
  let x := S.orderEmbOfFin rfl i
  have hx : x ∈ Icc 0 r := hS (S.orderEmbOfFin_mem rfl i)
  let q : unitInterval :=
    ⟨x/r,div_nonneg hx.1 hr.le,(div_le_one₀ hr).mpr hx.2⟩
  have hQ : (q:ℝ)*r = x := div_mul_cancel₀ x hr.ne'
  have hN : 0 < (S.card:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hLower : q ≤ unitIntervalGeneralizedInverse F u := by
    apply le_unitIntervalGeneralizedInverse_of_lt_level hF
    change (F q:ℝ) < (u:ℝ)
    rwa [hCount q,hQ,card_filter_lt_orderEmbOfFin S i]
  have hUpper : unitIntervalGeneralizedInverse F u ≤ q := by
    by_contra! h
    let y := ((q:ℝ)+(unitIntervalGeneralizedInverse F u:ℝ))/2
    change (q:ℝ) < (unitIntervalGeneralizedInverse F u:ℝ) at h
    have hY₀ : (q:ℝ) < y := by unfold y; linarith
    have hY₁ : y < (unitIntervalGeneralizedInverse F u:ℝ) := by unfold y; linarith
    let t : unitInterval :=
      ⟨y,q.2.1.trans hY₀.le,hY₁.le.trans (unitIntervalGeneralizedInverse F u).2.2⟩
    have hX : x < (t:ℝ)*r := by
      rw [← hQ]
      exact mul_lt_mul_of_pos_right hY₀ hr
    have hRank := succ_le_card_filter_lt_of_orderEmbOfFin_lt S i hX
    have hLe : (u:ℝ) ≤ (F t:ℝ) := by
      rw [hCount]
      apply hu₁.trans (div_le_div_of_nonneg_right _ hN.le)
      exact_mod_cast hRank
    have hLt : F t < u := lt_level_of_lt_unitIntervalGeneralizedInverse hY₁
    exact (show (F t:ℝ) < (u:ℝ) from hLt).not_ge hLe
  exact congrArg Subtype.val (le_antisymm hUpper hLower)

def empiricalQuantileRank {N : ℕ} (hN : 0 < N) (u : unitInterval) : Fin N :=
  ⟨⌈(N:ℝ)*(u:ℝ)⌉₊-1, by
    have h : ⌈(N:ℝ)*(u:ℝ)⌉₊ ≤ N := Nat.ceil_le.mpr
      (mul_le_of_le_one_right (Nat.cast_nonneg N) u.2.2)
    omega⟩

theorem empiricalQuantileRank_bounds {N : ℕ} (hN : 0 < N) {u : unitInterval}
    (hu : 0 < (u:ℝ)) :
    ((empiricalQuantileRank hN u).val:ℝ)/(N:ℝ) < (u:ℝ) ∧
      (u:ℝ) ≤ (((empiricalQuantileRank hN u).val:ℝ)+1)/(N:ℝ) := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  let k := ⌈(N:ℝ)*(u:ℝ)⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (mul_pos hN' hu)
  have h := Nat.sub_add_cancel (Nat.one_le_of_lt hk)
  have hL : (k-1:ℕ) < k := by omega
  have hR : (N:ℝ)*(u:ℝ) ≤ k := Nat.le_ceil _
  have he : ((k-1:ℕ):ℝ)+1 = (k:ℝ) := by exact_mod_cast h
  change (((k-1:ℕ):ℝ)/(N:ℝ) < (u:ℝ)) ∧ (u:ℝ) ≤ (((k-1:ℕ):ℝ)+1)/(N:ℝ)
  rw [div_lt_iff₀ hN',le_div_iff₀ hN',he,mul_comm (u:ℝ)]
  exact ⟨Nat.lt_ceil.mp hL,hR⟩

end NHBandPoisson
