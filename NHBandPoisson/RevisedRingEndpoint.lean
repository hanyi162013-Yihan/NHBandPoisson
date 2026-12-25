module

public import NHBandPoisson.RevisedRingSwitch

/-! Appendix C.6, Step 3. Transport the endpoint of a fixed monomial in (C.5).
The enlargement is local to the column used by the switch. -/

@[expose] public noncomputable section

open Finset

namespace NHBandPoisson.RevisedRing

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P : I → I → Prop} [DecidableRel P] {a t : I → ℕ}
variable {m : ℝ} {w : I → ℝ} {B : I → I → ℕ} {i j : I}

def cutTables (P : I → I → Prop) [DecidableRel P] (a t : I → ℕ) (m : ℝ) (w : I → ℝ)
    (i : I) : Finset (I → I → ℕ) :=
  (markedTables P a t i).filter (fun b ↦ ∀ u v, P u v → |(b u v : ℝ) - m| ≤ w v)

def endpointSum (P : I → I → Prop) [DecidableRel P] (a t : I → ℕ) (m : ℝ) (w : I → ℝ)
    (i : I) : ℝ :=
  ∑ b ∈ cutTables P a t m w i, tableWeight b

theorem endpointSum_nonneg : 0 ≤ endpointSum P a t m w i :=
  sum_nonneg fun B _ ↦ (tableWeight_pos B).le

theorem endpointSum_mono {w' : I → ℝ} (h : ∀ v, w v ≤ w' v) :
    endpointSum P a t m w i ≤ endpointSum P a t m w' i := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun B _ _ ↦ (tableWeight_pos B).le)
  intro B hb
  obtain ⟨hb,hc⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨hb,fun u v huv ↦ (hc u v huv).trans (h v)⟩

theorem cutTables_cell_pos (hj : P j i) (hm : w i < m) (hB : B ∈ cutTables P a t m w i) :
    0 < B j i := by
  have h := (abs_le.mp ((mem_filter.mp hB).2 j i hj)).1
  exact_mod_cast (show (0:ℝ) < B j i by linarith)

theorem switch_mem_cutTables (hi : P i i) (hj : P j i) (hm : w i < m)
    (hB : B ∈ cutTables P a t m w i) :
    switch i j B ∈ cutTables P a t m (fun v ↦ w v + if v=i then 1 else 0) j := by
  have hpos := cutTables_cell_pos hj hm hB
  obtain ⟨hb,hc⟩ := mem_filter.mp hB
  refine mem_filter.mpr ⟨switch_mem_markedTables hi hj hb hpos,fun u v huv ↦ ?_⟩
  by_cases hv : v = i
  · subst v
    simp only [↓reduceIte]
    have h : (switch i j B u i : ℝ) + (if u=j ∧ i=i then 1 else 0) =
        (B u i : ℝ) + (if u=i ∧ i=i then 1 else 0) := by exact_mod_cast switch_add hpos u i
    obtain ⟨hl,hu⟩ := abs_le.mp (hc u i huv)
    apply abs_le.mpr
    split_ifs at h <;> constructor <;> linarith
  · simpa [switch,hv] using hc u v huv

theorem switch_weight_le {S : I → ℝ} {κ : ℝ}
    (hi : P i i) (hj : P j i) (hij : i ≠ j) (hm : w i < m)
    (hS : 0 ≤ S i) (hκ : 0 ≤ κ * S j)
    (hratio : S i * (m + w i + 1) ≤ κ * S j * (m - w i)) (hB : B ∈ cutTables P a t m w i) :
    S i * tableWeight B ≤ κ * S j * tableWeight (switch i j B) := by
  have hb := cutTables_cell_pos hj hm hB
  have hc := (mem_filter.mp hB).2
  have hu : (B i i : ℝ)+1 ≤ m + w i + 1 := by linarith [(abs_le.mp (hc _ _ hi)).2]
  have hl : m - w i ≤ (B j i : ℝ) := by linarith [(abs_le.mp (hc _ _ hj)).1]
  have h := (mul_le_mul_of_nonneg_left hu hS).trans
    (hratio.trans (mul_le_mul_of_nonneg_left hl hκ))
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < B j i by exact_mod_cast hb)).mp
  rw [mul_assoc (S i), ← tableWeight_switch hij hb]
  linarith only [mul_le_mul_of_nonneg_right h (tableWeight_pos (switch i j B)).le]

/-- The old sum is bounded by the translated sum. Only the source column
gets a larger threshold, even if many translations are composed later. -/
theorem endpoint_step {S : I → ℝ} {κ : ℝ}
    (hi : P i i) (hj : P j i) (hij : i ≠ j) (hm : w i < m)
    (hS : 0 ≤ S i) (hκ : 0 ≤ κ * S j)
    (hratio : S i * (m + w i + 1) ≤ κ * S j * (m - w i)) :
    S i * endpointSum P a t m w i ≤
      κ * S j * endpointSum P a t m (fun v ↦ w v + if v=i then 1 else 0) j := by
  unfold endpointSum
  rw [mul_sum, mul_sum]
  have hinj : Set.InjOn (switch i j) (cutTables P a t m w i) := fun _ hb _ hd ↦
    switch_injective (cutTables_cell_pos hj hm hb) (cutTables_cell_pos hj hm hd)
  have himg : (cutTables P a t m w i).image (switch i j) ⊆
      cutTables P a t m (fun v ↦ w v + if v=i then 1 else 0) j := by
    intro D hD
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hD
    exact switch_mem_cutTables hi hj hm hb
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg himg
    (fun b _ _ ↦ mul_nonneg hκ (tableWeight_pos b).le))
  rw [sum_image hinj]
  exact sum_le_sum fun b hb ↦ switch_weight_le hi hj hij hm hS hκ hratio hb

end NHBandPoisson.RevisedRing
