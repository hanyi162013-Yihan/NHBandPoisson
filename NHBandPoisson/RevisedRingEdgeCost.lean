module

public import NHBandPoisson.RevisedRingRoundedEdges

/-! Quantitative edge estimates. An exterior count is controlled by
the exterior vertex cost and the conserved current. Missing directions
contribute only to the physical boundary term. -/

@[expose] public noncomputable section

open Finset
open NHBandPoisson.RevisedOpen
open scoped Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing

variable {W n : ℕ} {δ D q : ℝ} [NeZero n] {P : Fin n → Fin n → Prop} [DecidableRel P]
  {physical S : Finset (Fin n)} {x : Config W n}

structure RoundData (P : Fin n → Fin n → Prop) [DecidableRel P] (physical S : Finset (Fin n))
    (δ D q : ℝ) (x : Config W n) : Prop where
  shape : BandShape P physical
  scales : RoundScales W δ D q
  feasible : x ∈ carrier P W
  current : S=univ ∨ Flux D x
  outside : Admissible P W (threshold δ) S (energy q x)

def charge (W : ℕ) (D B : ℝ) :=
  (2*(D+1)*Real.log (2*(W:ℝ)) + 2*B)*W

private theorem square_to_abs {u m : ℝ} (hm : 12 ≤ m) (hu : u^2 ≤ (m/16)^2) :
    |u| ≤ m/16 := by
  by_contra! h
  have h' := mul_self_lt_mul_self (by linarith : 0≤m/16) h
  rw [← sq,← sq,sq_abs] at h'
  exact h'.not_ge hu

namespace RoundData

variable (h : RoundData P physical S δ D q x)
include h

omit h in
theorem budget (i : Fin n) :
    0 ≤ rowBudget P physical S W (energy q x) i :=
  rowBudget_nonneg (fun _ ↦ rowCost_nonneg) _

theorem charge_one (i : Fin n) :
    2 ≤ charge W D (rowBudget P physical S W (energy q x) i) := by
  have hw : 1 ≤ (W:ℝ) := by exact_mod_cast h.scales.width
  apply le_trans _ (le_mul_of_one_le_right _ hw)
  · nlinarith only [h.scales.log,h.scales.cost,budget (P:=P) (S:=S) (physical:=physical) (x:=x) (q:=q) i]
  · nlinarith only [h.scales.log,h.scales.cost,budget (P:=P) (S:=S) (physical:=physical) (x:=x) (q:=q) i]

theorem internal (i j : Fin n) (hij : Adjacent i j) :
    let u := ((if S=univ then 0 else x.2 i j-x.2 j i:ℕ):ℝ)
    u^2 ≤ D*(W:ℝ)*Real.log (2*(W:ℝ)) := by
  intro u
  have hz := h.scales.cost
  have hl := zero_le_one.trans h.scales.log
  by_cases he : S=univ
  · simp only [u,ite_eq_left he,Nat.cast_zero,zero_pow (by decide : (2:ℕ)≠0)]
    positivity
  · simp only [u,ite_eq_right he]
    by_cases hc : x.2 j i ≤ x.2 i j
    · rw [Nat.cast_sub hc]
      exact h.current.resolve_left he i j hij
    · rw [Nat.sub_eq_zero_of_le (not_le.mp hc).le,Nat.cast_zero,zero_pow (by decide : (2:ℕ)≠0)]
      positivity

theorem edge_estimate {i j : Fin n} (hi : i∈S) (hij : Adjacent i j) :
    let u := (roundEdge P S q x i j:ℝ)
    let m := margin W q
    u ≤ m+m/4 ∧ (u-m)^2 ≤ charge W D (rowBudget P physical S W (energy q x) i) := by
  intro u m
  have hm : 12 ≤ m := h.scales.big
  have hw : 1 ≤ (W:ℝ) := by exact_mod_cast h.scales.width
  let L := Real.log (2*(W:ℝ))
  have hl : 1 ≤ L := h.scales.log
  have hWL : 1 ≤ L*W := one_le_mul_of_one_le_of_one_le hl hw
  let B := rowBudget P physical S W (energy q x) i
  have hb : 0 ≤ B*W := mul_nonneg (budget (P:=P) (S:=S) (physical:=physical) (x:=x) (q:=q) i) (Nat.cast_nonneg _)
  have hD : 0 ≤ D*(W:ℝ)*L := mul_nonneg (mul_nonneg h.scales.cost (Nat.cast_nonneg _)) (zero_le_one.trans hl)
  have hsmall : D*(W:ℝ)*L ≤ (m/16)^2 := h.scales.small.trans h.scales.threshold_le
  change u ≤ m+m/4 ∧ (u-m)^2 ≤ (2*(D+1)*L+2*B)*W
  by_cases hp : P i j
  · by_cases hj : j∈S
    · let v := ((if S=univ then 0 else x.2 i j-x.2 j i:ℕ):ℝ)
      have hv : v^2 ≤ D*(W:ℝ)*L := h.internal i j hij
      have hv' := (abs_le.mp (square_to_abs hm (hv.trans hsmall))).2
      have hu : u = (⌊m⌋₊:ℝ)+v := by simp [u,m,v,roundEdge,hi,hj,hp]
      have hl₁ : (⌊m⌋₊:ℝ) ≤ m := h.scales.floor.1
      have hl₂ : m ≤ (⌊m⌋₊:ℝ)+1 := h.scales.floor.2
      have hs : ((⌊m⌋₊:ℝ)-m)^2 ≤ 1 := by nlinarith only [hl₁,hl₂]
      rw [hu]
      exact ⟨by linarith only [hm,hv',hl₁],
        by linarith only [hv,hs,hWL,hb,sq_nonneg ((⌊m⌋₊:ℝ)-m-v)]⟩
    · have hu : u = (x.2 i j:ℝ) := by simp [u,roundEdge,hj]
      let v := (x.2 j i:ℝ)
      have hne : S≠univ := fun he ↦ hj (he.symm ▸ mem_univ j)
      have hf : (u-v)^2 ≤ D*(W:ℝ)*L := by rw [hu]; exact h.current.resolve_left hne i j hij
      have hv : (v-m)^2 ≤ energy q x j * W := energy_cell h.scales.width q x (adjacent_symm hij)
      have hv' := (abs_le.mp (square_to_abs hm (hv.trans
        ((mul_le_mul_of_nonneg_right (h.outside (i,j) (mem_edgeBoundary.mpr ⟨hi,hj,hp⟩))
          (Nat.cast_nonneg W)).trans h.scales.threshold_le)))).2
      have hf' := (abs_le.mp (square_to_abs hm (hf.trans hsmall))).2
      have hB : energy q x j ≤ B := exterior_le_budget (e:=energy q x) (fun _ ↦ rowCost_nonneg) hj hp
      have hvB := hv.trans (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg W))
      exact ⟨by linarith only [hm,hv',hf'],
        by linarith only [hf,hvB,hWL,sq_nonneg (u-v-(v-m))]⟩
  · have hphys : i∈physical := Classical.byContradiction fun hp' ↦ hp (h.shape.interior i hp' j hij)
    have hu : u = 0 := by simp [u,roundEdge,hp,(mem_carrier.mp h.feasible).2.2 i j hp]
    have hm' : m ≤ W := by
      unfold m margin
      linarith only [mul_nonneg (Nat.cast_nonneg W) h.scales.nonneg,hw]
    have hB : (W:ℝ) ≤ B := by
      unfold B rowBudget
      rw [ite_eq_left hphys]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ ↦ by split; exact rowCost_nonneg; exact le_rfl)
    rw [hu]
    refine ⟨by linarith only [hm],?_⟩
    have hsq := pow_le_pow_left₀ (by linarith : 0≤m) hm' 2
    linarith only [hD,hWL,hb,hsq,mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg W)]

theorem internal_pos {i j : Fin n} (hi : i∈S) (hj : j∈S) (hij : P i j) :
    0 < roundEdge P S q x i j := by
  have hm := h.scales.big
  have hfloor := h.scales.floor.2
  have ht : (0:ℝ) < ⌊margin W q⌋₊ := by linarith
  rw [roundEdge,ite_eq_left ⟨hi,hj,hij⟩]
  exact Nat.add_pos_left (Nat.cast_pos.mp ht) _

end RoundData
end NHBandPoisson.RevisedRing
