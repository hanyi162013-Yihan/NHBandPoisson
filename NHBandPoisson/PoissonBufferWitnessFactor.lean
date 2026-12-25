module

public import NHBandPoisson.PoissonBufferWitness

/-! Positivity of an original marked table forces each selected crossing
cell to be positive. The refill preserves those cells even when unmarked
crossings vanish. An occupied cell suffices for a mark factor of 1/W. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {n W : ℕ}

theorem probeBuffer_markedCell_pos (W : ℕ) (r : Fin (n+1))
    (transverse : Bool) (κ : OpenPathEdgeAssignment n) (q : ℝ) (y : Fin n → ℝ)
    (x : KernelFullTable n) (hpos : 0 < growingDensityPinnedFixedSignTableWeight W r transverse κ q y x)
    (a : Fin n) :
    1 ≤ x.2 (κ.val a) (growingDensityPinnedColumnOwner r a) := by
  by_contra! h
  have hz : growingDensityPinnedFixedSignMarkFactor W r κ x a = 0 := by
    simp [growingDensityPinnedFixedSignMarkFactor,
      show x.2 (κ.val a) (growingDensityPinnedColumnOwner r a)=0 by omega]
  have hp : (∏ b, growingDensityPinnedFixedSignMarkFactor W r κ x b) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ a) hz
  simp [growingDensityPinnedFixedSignTableWeight,growingDensityPinnedFixedSignTableFactor,hp] at hpos

theorem probeBufferWitness_markedCell (W : ℕ) (r : Fin (n+1))
    (κ : OpenPathEdgeAssignment n) (q : ℝ)
    (e f : Fin n) (hef : e.val+2 ≤ f.val) (hr : r∉growingDensityPinnedWindowBetween e f)
    (x : KernelFullTable n) (hx : x∈growingDensityPinnedFeasibleTables W r)
    (he : x.2 e.castSucc e.succ ≤ W/2) (hf : x.2 f.castSucc f.succ ≤ W/2)
    (hb : 1 ≤ (W-kernelBalancedLevel W q)/3) (a : Fin n)
    (ha : a ∈ growingDensityPinnedWindowMarkedEdges κ (growingDensityPinnedWindowBetween e f))
    (hmark : 1 ≤ x.2 (κ.val a) (growingDensityPinnedColumnOwner r a)) :
    1 ≤ (probeBufferWitness W r q e f x).2 (κ.val a) (growingDensityPinnedColumnOwner r a) := by
  let R := growingDensityPinnedWindowBetween e f
  let u := probeBufferWitness W r q e f x
  have hi : κ.val a ∈ R := (Finset.mem_filter.mp ha).2
  have hd (i : Fin (n+1)) (h : i ∈ R) : 1 ≤ u.2 i i :=
    probeBufferWitness_diagonal W r q e f hef hr x he hf hb i h
  have hEdge (h : 1 ≤ x.2 a.castSucc a.succ) : 1 ≤ u.2 a.castSucc a.succ := by
    rw [show u.2 a.castSucc a.succ = _ from probeBufferWitness_edge W r q e f x a]
    split
    · exact hb
    · exact h
  rcases κ.property a with h|h <;> rcases growingDensityPinnedColumnOwner_incident r a with h'|h' <;>
    rw [h,h'] at hmark ⊢
  · exact hd _ (h ▸ hi)
  · exact hEdge hmark
  · obtain ⟨hRow,hCol,hSupp⟩ :=
      (mem_canonicalSupportedTables _ _ OpenAdjacent _).mp (Finset.mem_sigma.mp hx).2
    rw [probeBufferWitness_comm]
    apply hEdge
    rw [growingDensityTable_eq_transpose _ x.2 hRow hCol hSupp a.castSucc a.succ]
    exact hmark
  · exact hd _ (h ▸ hi)

theorem probeBufferWitness_factor_lower (hW : 2≤W) (r : Fin (n+1))
    (transverse : Bool) (κ : OpenPathEdgeAssignment n) (q D : ℝ) (hq : 0≤q) (hq' : q<1)
    (hD : 0≤D) (y : Fin n → ℝ) (hy : ∀ a, |y a|≤D)
    (e f : Fin n) (hef : e.val+2 ≤ f.val) (hr : r∉growingDensityPinnedWindowBetween e f)
    (x : KernelFullTable n) (hx : x∈growingDensityPinnedFeasibleTables W r)
    (he : x.2 e.castSucc e.succ ≤ W/2) (hf : x.2 f.castSucc f.succ ≤ W/2)
    (hb : 1 ≤ (W-kernelBalancedLevel W q)/3)
    (hpos : 0 < growingDensityPinnedFixedSignTableWeight W r transverse κ q y x) :
    (1/(W:ℝ))^((growingDensityPinnedWindowMarkedEdges κ (growingDensityPinnedWindowBetween e f)).card+1) *
      (Real.exp (-3*D)/3)^(growingDensityPinnedWindowBetween e f).card ≤
      growingDensityPinnedWindowFactor W r transverse κ q y (growingDensityPinnedWindowBetween e f)
        (probeBufferWitness W r q e f x) := by
  let R := growingDensityPinnedWindowBetween e f
  let u := probeBufferWitness W r q e f x
  let A := growingDensityPinnedTableCapacity W r u.1
  let c := 1/(W:ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  have hc₁ : c ≤ 1 := div_le_self zero_le_one (by exact_mod_cast (show 1≤W by omega))
  have hMark (a : Fin n) (ha : a ∈ growingDensityPinnedWindowMarkedEdges κ R) :
      c ≤ growingDensityPinnedFixedSignMarkFactor W r κ u a := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg W)
    exact_mod_cast probeBufferWitness_markedCell W r κ q e f hef hr x hx he hf hb a ha
      (probeBuffer_markedCell_pos W r transverse κ q y x hpos a)
  have hm : c^(growingDensityPinnedWindowMarkedEdges κ R).card ≤
      ∏ a∈growingDensityPinnedWindowMarkedEdges κ R,growingDensityPinnedFixedSignMarkFactor W r κ u a := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ hc) hMark
  have hRows : (Real.exp (-3*D)/3)^R.card≤∏ i∈R,growingDensityPinnedFixedSignRowFactor W r transverse A q y κ i := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun i _ ↦
      (growingDensityPinnedFixedSignRowFactor_bounds W r transverse A q D hq hq'.le hD y hy κ i).1)
  unfold growingDensityPinnedWindowFactor
  dsimp only
  rw [ite_eq_right hr,pow_succ' (1/(W:ℝ))]
  exact mul_le_mul (mul_le_mul hc₁ hm (pow_nonneg hc _) zero_le_one) hRows
    (by positivity) (mul_nonneg zero_le_one ((pow_nonneg hc _).trans hm))

end NHBandPoisson
