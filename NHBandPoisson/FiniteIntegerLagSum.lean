module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod

/-! The integer lags in a square of side n have multiplicities
(n - |lag|)₊. The normalized sums converge for absolutely summable weights. -/

@[expose] public noncomputable section

open Filter Function Set
open scoped Topology

namespace NHBandPoisson

def integerLagPairs (n : ℕ) (k : ℤ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ (p.2:ℤ)-(p.1:ℤ)=k)

theorem card_integerLagPairs_nat (n k : ℕ) :
    (integerLagPairs n (k:ℤ)).card = n-k := by
  classical
  have h : integerLagPairs n (k:ℤ) =
      (Finset.range (n-k)).image (fun i ↦ (i,i+k)) := by
    ext p
    obtain ⟨i,j⟩ := p
    simp only [integerLagPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_range,Finset.mem_image]
    constructor
    · rintro ⟨⟨hi,hj⟩,hDif⟩
      have hEq : j = i+k := by omega
      exact ⟨i,by omega,Prod.ext rfl hEq.symm⟩
    · rintro ⟨u,hu,he⟩
      have h₁ : u = i := congrArg Prod.fst he
      have h₂ : u+k = j := congrArg Prod.snd he
      exact ⟨⟨by omega,by omega⟩,by omega⟩
  rw [h,Finset.card_image_of_injective _ (fun _ _ he ↦ congrArg Prod.fst he),Finset.card_range]

theorem card_integerLagPairs_neg (n : ℕ) (k : ℤ) :
    (integerLagPairs n (-k)).card = (integerLagPairs n k).card := by
  let e := (Equiv.prodComm ℕ ℕ).toEmbedding
  have h : (integerLagPairs n k).map e = integerLagPairs n (-k) := by
    ext p
    obtain ⟨i,j⟩ := p
    rw [Finset.mem_map]
    simp only [integerLagPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
    constructor
    · rintro ⟨⟨a,b⟩,⟨⟨ha,hb⟩,hDif⟩,he⟩
      have h₁ : b = i := congrArg Prod.fst he
      have h₂ : a = j := congrArg Prod.snd he
      exact ⟨⟨by omega,by omega⟩,by omega⟩
    · rintro ⟨⟨hi,hj⟩,hDif⟩
      exact ⟨(j,i),⟨⟨hj,hi⟩,by omega⟩,rfl⟩
  rw [← h,Finset.card_map]

theorem card_integerLagPairs (n : ℕ) (k : ℤ) : (integerLagPairs n k).card = n-k.natAbs := by
  cases k with
  | ofNat k => exact card_integerLagPairs_nat n k
  | negSucc k =>
    have h : Int.negSucc k = -((k+1:ℕ):ℤ) := by omega
    rw [h,card_integerLagPairs_neg,card_integerLagPairs_nat,Int.natAbs_neg]
    rfl

theorem sum_integer_lags_eq_tsum (n : ℕ) (f : ℤ → ℝ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f ((j:ℤ)-(i:ℤ))) =
      ∑' k : ℤ, ((n-k.natAbs:ℕ):ℝ)*f k := by
  classical
  let P := Finset.range n ×ˢ Finset.range n
  let d (p : ℕ × ℕ) := (p.2:ℤ)-(p.1:ℤ)
  let K := P.image d
  have hMap (p : ℕ × ℕ) (hp : p ∈ P) : d p ∈ K := Finset.mem_image_of_mem _ hp
  have hOutside (k : ℤ) (hk : k ∉ K) : ((n-k.natAbs:ℕ):ℝ)*f k = 0 := by
    have hEmpty : integerLagPairs n k = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      change p ∈ P.filter (fun q ↦ d q = k) at hp
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
      exact hk (h₂ ▸ hMap p h₁)
    have he := card_integerLagPairs n k
    rw [hEmpty,Finset.card_empty] at he
    rw [← he,Nat.cast_zero,zero_mul]
  have hProd : (∑ p ∈ P, f (d p)) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f ((j:ℤ)-(i:ℤ)) := by
    dsimp only [P]
    rw [Finset.sum_product]
  rw [tsum_eq_sum (s := K) hOutside,← hProd]
  rw [← Finset.sum_fiberwise_of_maps_to' hMap f]
  apply Finset.sum_congr rfl
  intro k _
  change (∑ p ∈ integerLagPairs n k, f k) = _
  rw [Finset.sum_const,nsmul_eq_mul,card_integerLagPairs]

theorem tendsto_average_sum_integer_lags {f : ℤ → ℝ} (hf : Summable (fun k ↦ |f k|)) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f ((j:ℤ)-(i:ℤ)))/(n:ℝ))
      atTop (𝓝 (∑' k, f k)) := by
  let w (n : ℕ) (k : ℤ) := ((n-k.natAbs:ℕ):ℝ)/(n:ℝ)
  have hW (k : ℤ) : Tendsto (fun n : ℕ ↦ w n k) atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ ↦ (1:ℝ)-(k.natAbs:ℝ)/(n:ℝ)) atTop (𝓝 (1-0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (k.natAbs:ℝ))
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop k.natAbs,eventually_gt_atTop (0:ℕ)] with n hn hn₀
    have hnR : 0 < (n:ℝ) := by exact_mod_cast hn₀
    rw [show w n k = ((n-k.natAbs:ℕ):ℝ)/(n:ℝ) from rfl,Nat.cast_sub hn,sub_div,div_self hnR.ne']
  have h := tendsto_tsum_of_dominated_convergence (f := fun n k ↦ w n k*f k)
    (g := f) (bound := fun k ↦ |f k|) hf
    (fun k ↦ by simpa only [one_mul] using (hW k).mul_const (f k)) ?_
  · refine h.congr fun n ↦ ?_
    rw [sum_integer_lags_eq_tsum]
    simp_rw [w,div_eq_mul_inv,show ∀ k : ℤ, ((n-k.natAbs:ℕ):ℝ)*(n:ℝ)⁻¹*f k =
      (((n-k.natAbs:ℕ):ℝ)*f k)*(n:ℝ)⁻¹ from fun _ ↦ by ring,tsum_mul_right]
  · apply Eventually.of_forall
    intro n k
    have h₀ : 0 ≤ w n k := by dsimp [w]; positivity
    have h₁ : w n k ≤ 1 := by
      dsimp [w]
      by_cases hn : n = 0
      · simp [hn]
      · apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hn)).mpr
        exact_mod_cast Nat.sub_le n k.natAbs
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg h₀]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ (abs_nonneg (f k))

end NHBandPoisson
