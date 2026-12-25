module

public import NHBandPoisson.RevisedRingConfig

/-! Equal margins force a constant current. The global energy bound
therefore controls both directed counts on every boundary edge. -/

@[expose] public noncomputable section

open Finset
open NHBandPoisson.RevisedOpen
open scoped Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing

variable {W n : ℕ} [NeZero n] {P : Fin n → Fin n → Prop} [DecidableRel P]
  {physical : Finset (Fin n)} {x : Config W n}

def skew (B : Table (Fin n)) (i : Fin n) := (B i (i+1):ℝ) - B (i+1) i

theorem skew_constant (hs : BandShape P physical) (hx : x∈carrier P W) (i j : Fin n) :
    skew x.2 i=skew x.2 j := by
  have hc (b : Fin n) : skew x.2 b=skew x.2 (b+1) := by
    obtain ⟨hr,ht,h⟩ := mem_carrier.mp hx
    have he := (hr (b+1)).trans (ht (b+1)).symm
    rw [nominal_sum hs.size (b+1) _ (fun c h' ↦ h _ c (mt hs.localize h')),
      nominal_sum hs.size (b+1) _ (fun c h' ↦ h c _ (mt (fun h ↦ adjacent_symm (hs.localize h)) h')),
      add_sub_cancel_right] at he
    have hf := congrArg (fun n : ℕ ↦ (n:ℝ)) he
    push_cast at hf
    unfold skew
    linarith only [hf]
  have h (k : ℕ) : skew x.2 i=skew x.2 (i+(k:Fin n)) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ,← add_assoc,← hc,← ih]
  simpa only [Fin.cast_val_eq_self,add_sub_cancel] using h (j-i).val

theorem energy_cell (hW : 0<W) (q : ℝ) (x : Config W n) {i j : Fin n}
    (h : Adjacent i j) :
    ((x.2 i j:ℝ)-W*(1-q)/3)^2 ≤ energy q x i * W := by
  rcases (adjacent_iff_add_one _ _).mp h with rfl|h|h
  · exact rowCost_cell hW q _ (row x.2 i) 1
  · rw [← h]; exact rowCost_cell hW q _ (row x.2 i) 2
  · rw [show j=i-1 from eq_sub_iff_add_eq.mpr h]
    exact rowCost_cell hW q _ (row x.2 i) 0

def Flux (D : ℝ) (x : Config W n) : Prop :=
  ∀ i j, Adjacent i j → ((x.2 i j:ℝ)-x.2 j i)^2 ≤ D*(W:ℝ)*Real.log (2*(W:ℝ))

theorem flux_of_skew (h : ∀ i, skew x.2 i=0) : Flux 0 x := by
  intro i j hij
  rcases (adjacent_iff_add_one _ _).mp hij with rfl|h'|h'
  · simp
  · rw [← h']
    change (skew x.2 i)^2 ≤ _
    simp [h]
  · rw [← h',← neg_sub,neg_sq]
    change (skew x.2 j)^2 ≤ _
    simp [h]

theorem flux_of_total (hs : BandShape P physical) (hx : x∈carrier P W) (hW : 0<W)
    {q D : ℝ} (ht : (∑ i, energy q x i) ≤ D*((n:ℝ)*Real.log (2*(W:ℝ)))) :
    Flux (4*D) x := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hb (b : Fin n) : skew x.2 b ^ 2 ≤ 4*D*(W:ℝ)*Real.log (2*(W:ℝ)) := by
    have he (i : Fin n) : skew x.2 b ^ 2 ≤
        2*(W:ℝ)*(energy q x i + energy q x (i+1)) := by
      have ha : Adjacent i (i+1) := (adjacent_iff_add_one _ _).mpr (Or.inr (Or.inl rfl))
      rw [skew_constant hs hx b i,skew]
      linarith only [energy_cell hW q x ha,energy_cell hW q x (adjacent_symm ha),
        sq_nonneg ((x.2 i (i+1):ℝ)+x.2 (i+1) i-2*(W*(1-q)/3))]
    have hsum := sum_le_sum (s:=univ) (fun i _ ↦ he i)
    have hr : ∑ i, energy q x (i+1) = ∑ i, energy q x i := by
      simpa only [finRotate_apply] using Equiv.sum_comp (finRotate n) (energy q x)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,sum_add_distrib,hr] at hsum
    apply le_of_mul_le_mul_left _ hn
    linarith only [hsum,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) W)]
  intro i j hij
  rcases (adjacent_iff_add_one _ _).mp hij with rfl|he|he
  · rw [sub_self,zero_pow (by decide : (2:ℕ)≠0)]
    exact (sq_nonneg _).trans (hb i)
  · rw [← he]
    exact hb i
  · rw [← he,← neg_sub,neg_sq]
    exact hb j

end NHBandPoisson.RevisedRing
