module

public import NHBandPoisson.CrossoverGreedyRefinedStarts
public import NHBandPoisson.CrossoverVolterraStateEnergy

/-! The refined Volterra kernel has small within-interval row energy.
Only local transfers enter the state recurrence across those intervals. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {L : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
local notation "J" => Fin L
local notation "I" => J×F
local notation "T" => GinibreLineInterval L
local notation "M" => Matrix F F ℂ

theorem ginibreRefinedVolterraStateBounds (H : J → M) (f : T → ℝ) (τ : ℝ)
    {m : ℕ} (hm : 0 < m) {B : ℝ} (hB : 0≤B)
    (hLocal : ∀ s∈ginibreGreedyIntervalPartition f τ, ∀ {a b : J},
      s.val.1.val≤a.val → a≤b → b.val≤s.val.2.val →
      ∀ i j, ‖ginibreVolterraSiteTransfer H b a i j‖≤B) :
    let s := ginibreRefinedGreedySiteStart f τ m
    let V := ginibreResetVolterraMatrix H s Fin.val
    (∀ a b, ‖V a b‖≤B) ∧
    (∀ a, ∑ b, ‖V a b‖^2≤(m:ℝ)*(Fintype.card F:ℝ)*B^2) ∧
    (∀ a, ∑ b, ‖ginibreVolterraStateOutput H s a b‖^2≤(Fintype.card F:ℝ)*B^2) ∧
    ginibreComplexFrobeniusSq (ginibreVolterraStateInput H s)≤(L:ℝ)*(Fintype.card F:ℝ)^2*B^2 ∧
    ginibreComplexFrobeniusSq (ginibreVolterraStateStep H s)≤
      ((Finset.univ.filter (ginibreVolterraActiveStart s)).card:ℝ)*(Fintype.card F:ℝ)^2*B^2 := by
  intro s V
  let g := ginibreGreedySiteStart f τ
  let p := ginibreGreedySiteInterval f τ
  have hg (a : J) : g a≤s a := le_max_left _ _
  have hs (a : J) : s a≤a := ginibreRefinedGreedySiteStart_le f τ m a
  have hp (a : J) : a.val<(p a).val.val.2.val :=
    (Finset.mem_Ico.mp (mem_ginibreCutInterval.mp (ginibreGreedySiteInterval_mem f τ a))).2
  have hV (a b : I) : ‖V a b‖≤B := by
    unfold V ginibreResetVolterraMatrix
    split_ifs with h
    · exact hLocal (p a.1).val (p a.1).property ((hg a.1).trans h.1) h.2.le (hp a.1).le a.2 b.2
    · simpa using hB
  have hRow (a : I) : ∑ b, ‖V a b‖^2≤(m:ℝ)*(Fintype.card F:ℝ)*B^2 := by
    let u := (s a.1).val
    let t : Finset I := Finset.univ.filter fun b ↦ u≤b.1.val ∧ b.1.val<u+m
    have ha : a.1.val<u+m := ginibreRefinedGreedySiteStart_width f τ hm a.1
    have hz (b : I) (hb : b∉t) : V a b=0 := by
      apply ite_eq_right
      rintro ⟨h₁,h₂⟩
      exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁,(show b.1.val<a.1.val from h₂).trans ha⟩)
    have hcard : t.card≤m*Fintype.card F := by
      let t' := (Finset.Ico u (u+m)).product (Finset.univ : Finset F)
      calc
        _ ≤ t'.card := Finset.card_le_card_of_injOn (fun b : I ↦ (b.1.val,b.2))
          (by intro b hb; simpa [t,t',and_assoc] using hb)
          (by intro b _ c _ h
              change (b.1.val,b.2)=(c.1.val,c.2) at h
              exact Prod.ext (Fin.ext (congrArg (fun z : ℕ×F ↦ z.1) h))
                (congrArg (fun z : ℕ×F ↦ z.2) h))
        _ = _ := by simp [t',Nat.card_Ico]
    calc
      _ = ∑ b ∈ t, ‖V a b‖^2 := by
        symm
        exact Finset.sum_subset (Finset.subset_univ t) (by intro b _ hb; simp [hz b hb])
      _ ≤ ∑ _b ∈ t, B^2 := Finset.sum_le_sum fun b _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hV a b) 2
      _ = (t.card:ℝ)*B^2 := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        rw [← Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
  have hOut (a : J) (i j : F) : ‖ginibreVolterraSiteTransfer H a (s a) i j‖≤B :=
    hLocal (p a).val (p a).property (hg a) (hs a) (hp a).le i j
  have hIn {q b : J} (hq : ginibreVolterraActiveStart s q)
      (hb : s (ginibrePreviousSite q)≤b) (hbq : b<q) (i j : F) :
      ‖ginibreVolterraSiteTransfer H q b i j‖≤B := by
    let a := ginibrePreviousSite q
    have he := hp a
    have hq₀ := hq.2
    have hEnd : q.val≤(p a).val.val.2.val := by
      change q.val-1<(p a).val.val.2.val at he
      omega
    exact hLocal (p a).val (p a).property ((hg a).trans hb) hbq.le hEnd i j
  exact ⟨hV,hRow,(ginibreVolterraStateEnergy_le H s
    (ginibreRefinedGreedySiteStart_monotone f τ m) hs hB hOut hIn).2⟩

end NHBandPoisson
