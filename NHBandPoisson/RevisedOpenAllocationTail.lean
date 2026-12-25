module

public import NHBandPoisson.RevisedOpenCutEvent

/-! Conditional table tails for the full marked determinant. The bound
is uniform in the mark, the positive profile, and the choice of an
active set in the expression for the discarded measure. -/

@[expose] public noncomputable section

open Finset
open NHBandPoisson.RevisedRing

namespace NHBandPoisson.RevisedOpen

variable {W k n : ℕ} {δ θ T : ℝ} {z : ℂ} {y : Fin n → ℝ}

theorem allocation_tail (hc : CutScale δ θ T) (h : Ready W δ (‖z‖^2)) (hδ' : δ≤1)
    (hn : 3≤n+1) (hs : n+1≤W^2) (hy : y∉badProfile W n θ T)
    {r : Fin (n+1) → Fin (n+1)} (hr : ∀ j,OpenAdjacent (r j) j)
    {a : (Fin (n+1) → Fin W) → ℝ} (ha : ∀ l,0≤a l)
    (hchange : ∀ l l' (S : Finset (Fin (n+1))), (∀ i∉S,l' i=l i) → a l ≤ (W:ℝ)^(3*S.card)*a l') :
    (∑ x∈carrier OpenAdjacent W,weight (‖z‖^2) r a x *
      rejection W z y θ T x.1 (remove r x.2)) ≤
      (W:ℝ)⁻¹^8 * ∑ x∈carrier OpenAdjacent W,weight (‖z‖^2) r a x := by
  classical
  let q := ‖z‖^2
  let B (x : Config W (n+1)) := Controlled OpenAdjacent W (pathEnds n)
    (pathCost δ) (admissibleCost δ) (energy q x)
  let U : Finset (Config W (n+1)) := carrier OpenAdjacent W
  let V := U.filter fun x ↦ ¬B x
  let p := weight q r a
  have hp (x) : 0≤p x := weight_nonneg (sq_nonneg _) _ ha x
  have hshape := bandShape_open hn
  have hround (S : Finset (Fin (n+1))) (_ : S.Nonempty) :=
    RevisedRing.local_comparison (S:=S) (allowed:=fun _ ↦ True) hshape h.scales hr ha hchange
      (fun _ hx _ ↦ Or.inr (open_flux hn hx))
  have hsum : (∑ x∈V,p x)≤(W:ℝ)⁻¹^11 * ∑ x∈U,p x :=
    union_bad_sum h.large.width (by simpa using hs) (filter_subset _ _) (fun x _ ↦ hp x)
      (fun x _ _ ↦ rowCost_nonneg) (encode_injOn hshape W) hround
      (fun _ hx ↦ ⟨trivial,(mem_filter.mp hx).2⟩)
  have hW := h.scales.width
  refine le_trans (b:=∑ x∈V,p x) ?_ (hsum.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hW))
      (by norm_num)) (sum_nonneg fun x _ ↦ hp x)))
  rw [show V=U.filter (fun x ↦ ¬B x) from rfl,sum_filter]
  refine sum_le_sum fun x hx ↦ ?_
  by_cases hb : B x
  · rw [rejection_zero hc h hδ' hn hx hy hb,mul_zero,ite_eq_right (not_not.mpr hb)]
  · rw [ite_eq_left hb]
    exact mul_le_of_le_one_right (hp x) (rejection_unit _ _).2

def discardFunction (k : ℕ) (A : Finset (Fin (n+1))) (θ T : ℝ)
    (i : Fin (n+1)) (z : ℂ) (y : Fin n → ℝ) :=
  ∑ l : Counts k n,forcedWeight z l*
    discarded (k+1) A (threshold (k+1) θ T) (some i) (retained (k+1) n θ T)
      (insertionPosition l (z,y))

theorem discarded_unit (A : Finset (Fin (n+1))) (i : Fin (n+1))
    {ω : Position n} (hμ : ∀ j,0<ω.2.1 j) :
    let F := discarded W A (threshold W θ T) (some i) (retained W n θ T)
    0≤F ω ∧ F ω ≤ uncut W A (some i) ω := by
  intro F
  unfold F discarded
  by_cases h : ω∈retained W n θ T
  · rw [Set.indicator_of_mem h]
    exact ⟨sub_nonneg.mpr (inside_le hμ).2,sub_le_self _ (inside_le hμ).1⟩
  · rw [Set.indicator_of_notMem h,sub_zero]
    exact ⟨uncut_nonneg _ _ hμ,le_rfl⟩

theorem discardFunction_le (hn : 0<n) (A : Finset (Fin (n+1))) (i : Fin (n+1)) :
    discardFunction k A θ T i z y ≤ markedFunction k i z y := by
  have he : Expansion k (markedFunction k i) (uncut (k+1) A (some i)) := exactCounts k hn A (some i)
  rw [discardFunction,he z y]
  exact sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
    (discarded_unit _ _ (profileMass_pos y)).2 (forcedWeight_nonneg z l)

theorem discardFunction_good (hc : CutScale δ θ T) (h : Ready (k+1) δ (‖z‖^2)) (hδ' : δ≤1)
    (hn : 3≤n+1) (hs : n+1≤(k+1)^2) (hy : y∉badProfile (k+1) n θ T)
    (A : Finset (Fin (n+1))) (i : Fin (n+1)) :
    discardFunction k A θ (8*T) i z y≤((k+1:ℕ):ℝ)⁻¹^8*markedFunction k i z y := by
  let p (l : Counts k n) := (countFiber (profileMass y) z l).markedPoly i
  have ht := compare_allocations (q:=‖z‖^2) (t:=((k+1:ℕ):ℝ)⁻¹^8)
    (bandShape_open hn) p (rejection (k+1) z y θ T)
    (fun _ _ ↦ marked_assignable _ _) (fun d r _ hr ↦
      allocation_tail hc h hδ' hn hs hy hr
        (fun l ↦ (count_model (profileMass_pos y) z l).marked_nonneg i d)
        (fun l l' S he ↦ mark_cost (profileMass_pos y) z i l l' S he d))
  have he : Expansion k (markedFunction k i) (uncut (k+1) A (some i)) :=
    exactCounts k (by omega) A (some i)
  rw [discardFunction,he z y]
  simp_rw [discarded_eq]
  exact ht

end NHBandPoisson.RevisedOpen
