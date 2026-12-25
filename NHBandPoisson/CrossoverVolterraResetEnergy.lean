module

public import NHBandPoisson.CrossoverVolterraDefectRefinement
public import NHBandPoisson.CrossoverRefinedVolterra

/-! A narrow reset range controls the pointwise size and row energy
of the local Volterra kernel. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {L : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
local notation "J" => Fin L
local notation "I" => J×F
local notation "M" => Matrix F F ℂ

theorem ginibreResetVolterraMatrix_energy_le_of_start_width
    (H : J → M) (s : J → J) {m : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hWidth : ∀ a : J, a.val < (s a).val+m)
    (hLocal : ∀ a b : J, s a ≤ b → b ≤ a → ∀ i j, ‖ginibreVolterraSiteTransfer H a b i j‖ ≤ B) :
    let V := ginibreResetVolterraMatrix H s Fin.val
    (∀ a b, ‖V a b‖ ≤ B) ∧
    (∀ a, ∑ b, ‖V a b‖^2 ≤ (m:ℝ)*(Fintype.card F:ℝ)*B^2) := by
  intro V
  have hV (a b : I) : ‖V a b‖≤B := by
    unfold V ginibreResetVolterraMatrix
    split_ifs with h
    · exact hLocal _ _ h.1 h.2.le a.2 b.2
    · simpa using hB
  have hRow (a : I) : ∑ b, ‖V a b‖^2≤(m:ℝ)*(Fintype.card F:ℝ)*B^2 := by
    let u := (s a.1).val
    let t : Finset I := Finset.univ.filter fun b ↦ u≤b.1.val ∧ b.1.val<u+m
    have ha : a.1.val<u+m := hWidth a.1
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
  exact ⟨hV,hRow⟩

end NHBandPoisson
