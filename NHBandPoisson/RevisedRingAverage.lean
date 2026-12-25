module

public import NHBandPoisson.RevisedRingEndpoint
public import NHBandPoisson.RingBlockRotation

/-! Appendix C.6, Step 3. Average a marked endpoint over a short
forward arc. The accumulated cost is bounded by exp(C) independently of
the length of the ring and of the degree of the monomial. -/

@[expose] public noncomputable section

open Finset
open scoped Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P : I → I → Prop} [DecidableRel P] {a t : I → ℕ}
variable {m κ : ℝ} {w S : I → ℝ} {e : ℕ → I} {J : ℕ}

private def arcRadius (w : I → ℝ) (e : ℕ → I) (k : ℕ) (v : I) : ℝ :=
  w v + if v ∈ (range k).image e then 1 else 0

omit [Fintype I] in
private theorem arcRadius_fresh (hinj : Set.InjOn e (range J)) (k : ℕ) (hk : k < J) :
    arcRadius w e k (e k) = w (e k) := by
  have h : e k ∉ (range k).image e := by
    intro h
    obtain ⟨l,hl,he⟩ := mem_image.mp h
    have heq := hinj (mem_range.mpr ((mem_range.mp hl).trans hk)) (mem_range.mpr hk) he
    exact (mem_range.mp hl).ne heq
  simp [arcRadius, h]

omit [Fintype I] in
private theorem arcRadius_step (hinj : Set.InjOn e (range J)) (k : ℕ) (hk : k < J) :
    arcRadius w e (k+1) = fun v ↦ arcRadius w e k v + if v=e k then 1 else 0 := by
  funext v
  by_cases hv : v = e k
  · subst v
    rw [arcRadius_fresh hinj k hk]
    simp [arcRadius, range_add_one]
  · simp [arcRadius, range_add_one, hv]

theorem endpoint_along_arc (hinj : Set.InjOn e (range J)) (hκ : 0 ≤ κ)
    (hS : ∀ i, 0 ≤ S i) (hm : ∀ i, w i < m) (hi : ∀ i, P i i)
    (hj : ∀ k, k+1 < J → P (e (k+1)) (e k))
    (hr : ∀ k, k+1 < J → S (e k) * (m+w (e k)+1) ≤
      κ * S (e (k+1)) * (m-w (e k))) (k : ℕ) (hk : k < J) :
    S (e 0) * endpointSum P a t m w (e 0) ≤
      κ^k * (S (e k) * endpointSum P a t m (fun v ↦ w v+1) (e k)) := by
  have h : S (e 0) * endpointSum P a t m w (e 0) ≤
      κ^k * (S (e k) * endpointSum P a t m (arcRadius w e k) (e k)) := by
    induction k with
    | zero =>
      have he : arcRadius w e 0 = w := by funext v; simp [arcRadius]
      simp [he]
    | succ k ih =>
      have hk' := (Nat.lt_succ_self k).trans hk
      have hne : e k ≠ e (k+1) := fun he ↦ (Nat.lt_succ_self k).ne
        (hinj (mem_range.mpr hk') (mem_range.mpr hk) he)
      rw [arcRadius_step hinj k hk', pow_succ, mul_assoc (κ^k), ← mul_assoc κ]
      apply (ih hk').trans
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hκ _)
      apply endpoint_step (hi _) (hj k hk) hne _ (hS _) (mul_nonneg hκ (hS _))
      · rw [arcRadius_fresh hinj k hk']
        exact hr k hk
      · rw [arcRadius_fresh hinj k hk']
        exact hm _
  apply h.trans
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (endpointSum_mono ?_) (hS _)) (pow_nonneg hκ _)
  intro v
  unfold arcRadius
  split <;> linarith

theorem endpoint_average {η C : ℝ} (hη : 0 < η) (hC : 0 ≤ C)
    (hinj : Set.InjOn e (range ⌈η⁻¹⌉₊))
    (hS : ∀ i, 0 ≤ S i) (hm : ∀ i, w i < m) (hi : ∀ i, P i i)
    (hj : ∀ k, k+1 < ⌈η⁻¹⌉₊ → P (e (k+1)) (e k))
    (hr : ∀ k, k+1 < ⌈η⁻¹⌉₊ → S (e k) * (m+w (e k)+1) ≤
      (1+C*η) * S (e (k+1)) * (m-w (e k))) :
    S (e 0) * endpointSum P a t m w (e 0) ≤
      η * Real.exp C * ∑ v, S v * endpointSum P a t m (fun u ↦ w u+1) v := by
  let G := fun v ↦ S v * endpointSum P a t m (fun u ↦ w u+1) v
  let D := S (e 0) * endpointSum P a t m w (e 0)
  let J := ⌈η⁻¹⌉₊
  have hG (v : I) : 0 ≤ G v := mul_nonneg (hS _) endpointSum_nonneg
  have hd : 0 ≤ D := mul_nonneg (hS _) endpointSum_nonneg
  have h : ∀ k ∈ range J, D ≤ Real.exp C * G (e k) := by
    intro k hk
    have hk' : k < ⌈η⁻¹⌉₊ := mem_range.mp hk
    apply (endpoint_along_arc (a := a) (t := t) hinj (by positivity : 0 ≤ 1+C*η)
      hS hm hi hj hr k hk').trans
    apply mul_le_mul_of_nonneg_right _ (hG _)
    have hlen := (lt_div_iff₀ hη).mp (show (k:ℝ) < 1/η by
      rw [one_div]; exact Nat.lt_ceil.mp hk')
    calc
      _ ≤ (Real.exp (C * η))^k := pow_le_pow_left₀ (by positivity)
        (by rw [add_comm]; exact Real.add_one_le_exp _) k
      _ ≤ _ := by
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hlen.le hC])
  have hs := sum_le_sum h
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← sum_image hinj] at hs
  have hsub := sum_le_sum_of_subset_of_nonneg (subset_univ ((range J).image e))
    (fun v _ _ ↦ hG v)
  have hlen : η⁻¹ ≤ (J:ℝ) := Nat.le_ceil _
  change D ≤ _ * ∑ v, G v
  calc
    D = η * (η⁻¹ * D) := by rw [← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul]
    _ ≤ η * (Real.exp C * ∑ v, G v) := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hlen hd).trans (hs.trans
        (mul_le_mul_of_nonneg_left hsub (Real.exp_pos _).le))) hη.le
    _ = _ := (mul_assoc _ _ _).symm

/-- Specialization to the actual periodic support relation of the band model. -/
theorem ring_endpoint_average {n : ℕ} [NeZero n] {η C m : ℝ} {S w : Fin n → ℝ}
    (a t : Fin n → ℕ) (i : Fin n) (hη : 0 < η) (hC : 0 ≤ C) (hn : η⁻¹ ≤ (n:ℝ))
    (hS : ∀ i, 0 ≤ S i) (hm : ∀ i, w i < m)
    (hr : ∀ i, S i * (m+w i+1) ≤ (1+C*η) * S (i+1) * (m-w i)) :
    S i * endpointSum Adjacent a t m w i ≤
      η * Real.exp C * ∑ v, S v * endpointSum Adjacent a t m (fun u ↦ w u+1) v := by
  let e (k : ℕ) := i + (k : Fin n)
  have hs (k : ℕ) : e (k+1) = e k + 1 := by simp [e, add_assoc]
  have hi : Set.InjOn e (range ⌈η⁻¹⌉₊) := by
    intro k hk l hl h
    have hkl := congrArg Fin.val (add_left_cancel (show i + (k : Fin n) = i + (l : Fin n) from h))
    have hJ := Nat.ceil_le.mpr hn
    simpa only [Fin.val_natCast, Nat.mod_eq_of_lt ((mem_range.mp hk).trans_le hJ),
      Nat.mod_eq_of_lt ((mem_range.mp hl).trans_le hJ)] using hkl
  have hj (k : ℕ) (_ : k+1 < ⌈η⁻¹⌉₊) : Adjacent (e (k+1)) (e k) :=
    (adjacent_iff_add_one _ _).mpr (Or.inr (Or.inr (hs k).symm))
  have he := endpoint_average (a := a) (t := t) hη hC hi hS hm (fun _ ↦ Or.inl rfl) hj
    (fun k _ ↦ by rw [hs]; exact hr _)
  simpa only [e, Nat.cast_zero, add_zero] using he

end NHBandPoisson.RevisedRing
