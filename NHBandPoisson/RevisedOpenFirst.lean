module

public import NHBandPoisson.RevisedOpenShares

/-! First-order cancellation on internal edges and the one-term
estimate on the two edges crossing the boundary of the active interval. -/

@[expose] public noncomputable section

open Finset
open NHBandPoisson.RevisedRing

namespace NHBandPoisson.RevisedOpen

variable {n : ℕ} {A : Finset (Fin (n+1))} {τ : Fin (n+1) → ℝ} {δ : ℝ} {f : Fiber n}

structure RowData (f : Fiber n) : Prop where
  pos : ∀ i, 0 < f.μ i
  own : ∀ i, f.μ i ≤ f.S i
  adjacent : ∀ e : Fin n, f.μ e.succ ≤ f.S e.castSucc ∧ f.μ e.castSucc ≤ f.S e.succ
  center : ∀ i, f.x i = f.μ i / f.S i
  right : ∀ e : Fin n, f.s e.castSucc = f.μ e.succ / f.S e.castSucc

theorem physical_rows {W : ℕ} {ω : Position n} {χ : ℝ → Table (Fin (n+1)) → ℝ}
    {u : Fin (n+1) → ℝ} (hμ : ∀ i, 0 < ω.2.1 i) :
    RowData (physical W χ u ω) :=
  ⟨hμ, own_mass hμ, adjacent_masses hμ, center_mass hμ, right_mass hμ⟩

theorem RowData.S_pos (h : RowData f) (i) : 0 < f.S i := (h.pos i).trans_le (h.own i)

theorem signed_magnitude (hd : RowData f) (hδ : 0 < δ) (hq : 0 ≤ f.q)
    (hb : δ ≤ 1 - f.q) (ht : Typical f A δ τ) (e : Fin n) (s : Bool) :
    |signedWeight A f.μ f.b e s| ≤ 100/δ^2 * markWeight A f.S e s := by
  have ha (i j) (h : i ∈ A) (hji : f.μ j ≤ f.S i) :
      |f.μ j * f.b i| ≤ 100/δ^2 * f.S i := by
    obtain ⟨h₀,_,_,hx,ht'⟩ := ht i h
    obtain ⟨hβ,hβ',_⟩ := beta_estimates hδ hq hb h₀ hx ht'
    have hle : 4/δ ≤ 100/δ^2 := by
      rw [div_le_div_iff₀ hδ (by positivity)]
      nlinarith
    rw [Fiber.b,abs_of_nonneg (mul_nonneg (hd.pos j).le hβ), mul_comm]
    exact mul_le_mul (hβ'.trans hle) hji (hd.pos j).le (by positivity)
  cases s
  · by_cases h : e.succ ∈ A
    · simpa [signedWeight,markWeight,ends,h] using ha _ _ h (hd.adjacent e).2
    · simp [signedWeight,markWeight,ends,h]
  · by_cases h : e.castSucc ∈ A
    · simpa [signedWeight,markWeight,ends,h] using ha _ _ h (hd.adjacent e).1
    · simp [signedWeight,markWeight,ends,h]

theorem path_first (hd : RowData f) (hW : 0 < f.W)
    (hδ : 0 < δ) (hq : 0 ≤ f.q) (hb : δ ≤ 1 - f.q) (ht : Typical f A δ τ)
    (e : Fin n) (B : Table (Fin (n+1)))
    (hcount : ∀ s, 2 ≤ (ends A e).count B s)
    (hclose : ∀ s, |(ends A e).count B s - f.m| ≤ τ (ends A e).col * f.W) :
    (ends A e).FirstBound B (signedWeight A f.μ f.b e) (markWeight A f.S e)
      (100/δ^2) (edgeScale A τ e) := by
  by_cases h : e.castSucc ∈ A ∧ e.succ ∈ A
  · obtain ⟨h₁,h₂⟩ := h
    obtain ⟨hα,_,hs,_,ht₁⟩ := ht _ h₁
    obtain ⟨hβ,_,_,hx,ht₂⟩ := ht _ h₂
    rw [hd.right] at hs
    rw [hd.center] at hx
    have he : edgeScale A τ e = max (τ e.castSucc) (τ e.succ) := ite_eq_left ⟨h₁,h₂⟩
    rw [he]
    refine regular_firstBound (by exact_mod_cast hW : (0:ℝ) < f.W) hδ hq hb
      (max_le hα hβ) (hd.pos _).le (hd.pos _).le (hd.S_pos _) (hd.S_pos _)
      (hd.own e.castSucc) (hd.adjacent e).2 (hd.adjacent e).1 (hd.own e.succ)
      (hs.trans (le_max_left _ _)) (hx.trans (le_max_right _ _))
      (ht₁.trans (le_max_left _ _)) (ht₂.trans (le_max_right _ _))
      (fun i ↦ (hclose i).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))) hcount
      ?_ ?_ ?_ ?_
    · simp [ends,h₁]
    · simp [signedWeight,h₁,Fiber.b,hd.center]
    · simp [signedWeight,h₂,Fiber.b,hd.center]
    · simp [markWeight,ends,h₁]
    · simp [markWeight,ends,h₂]
  · have hmag (s) : |(ends A e).scaled (signedWeight A f.μ f.b e) B s| ≤
        100/δ^2 * (ends A e).scaled (markWeight A f.S e) B s := by
      unfold Endpoints.scaled
      rw [abs_mul,abs_of_nonneg ((ends A e).count_nonneg B s),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (signed_magnitude hd hδ hq hb ht e s)
        ((ends A e).count_nonneg B s)
    refine ⟨hmag,?_,fun i hi ↦ ((hcount i).not_gt hi).elim⟩
    rw [edgeScale,ite_eq_right h,mul_one,mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ hmag i)

end NHBandPoisson.RevisedOpen
