module

public import NHBandPoisson.CrossoverVolterraDefectCuts

/-! The input at a regular cut agrees with the clipped transfer. At a
defective cut the last step has been separated before comparison. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {L : ℕ} [NeZero L] {F : Type*} [Fintype F] [DecidableEq F]
local notation "J" => Fin L
local notation "I" => J × F
local notation "M" => Matrix F F ℂ

omit [NeZero L] in
theorem ginibreVolterraSiteTransfer_eq_of_adjacent_eq
    (H K : J → M) (hH : ∀ i, IsUnit (H i).det) (hK : ∀ i, IsUnit (K i).det)
    {a b : J} (hab : a ≤ b)
    (h : ∀ q : J, a < q → q ≤ b →
      ginibreVolterraSiteTransfer H q (ginibrePreviousSite q) =
        ginibreVolterraSiteTransfer K q (ginibrePreviousSite q)) :
    ginibreVolterraSiteTransfer H b a = ginibreVolterraSiteTransfer K b a := by
  have base (G : J → M) (hG : ∀ i, IsUnit (G i).det) (i : J) :
      ginibreVolterraSiteTransfer G i i = 1 := by
    unfold ginibreVolterraSiteTransfer
    rw [← Matrix.conjTranspose_mul,(G i).nonsing_inv_mul (hG i),Matrix.conjTranspose_one]
  have aux : ∀ m : ℕ, ∀ b : J, b.val = m → a ≤ b →
      (∀ q : J, a < q → q ≤ b →
        ginibreVolterraSiteTransfer H q (ginibrePreviousSite q) =
          ginibreVolterraSiteTransfer K q (ginibrePreviousSite q)) →
      ginibreVolterraSiteTransfer H b a = ginibreVolterraSiteTransfer K b a := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        intro b hm hab h
        obtain he | hlt := hab.eq_or_lt
        · subst b
          rw [base H hH,base K hK]
        · let p := ginibrePreviousSite b
          have hb₀ : 0 < b.val := (Nat.zero_le a.val).trans_lt hlt
          have hpb : p < b := ginibrePreviousSite_lt hb₀
          have hap : a ≤ p := ginibrePreviousSite_le_of_lt hlt
          have hp := ih p.val (show p.val<m by rw [← hm]; exact hpb) p rfl hap
            (fun q haq hqp => h q haq (hqp.trans hpb.le))
          rw [← ginibreVolterraSiteTransfer_mul H hH b p a, ← ginibreVolterraSiteTransfer_mul K hK b p a,
            hp,show ginibreVolterraSiteTransfer H b p = _ from h b hlt le_rfl]
  exact aux b.val b rfl hab h

omit [NeZero L] in
theorem norm_ginibreVolterraSiteTransfer_entry_le
    (H : J → M) (a b : J) (i j : F) :
    ‖ginibreVolterraSiteTransfer H a b i j‖ ≤ ‖ginibreVolterraSiteTransfer H a b‖ :=
  norm_entry_le_ginibreL2OperatorNorm _ i j

theorem ginibreVolterraDefectRefinedStateEnergy_le
    (H K : J → M) (hH : ∀ i, IsUnit (H i).det) (hK : ∀ i, IsUnit (K i).det)
    (s : J → J) (D : Finset J) (hs : Monotone s) (hStart : ∀ i, s i ≤ i)
    {B : ℝ} (hB : 0 ≤ B)
    (hEq : ∀ q ∉ D, ginibreVolterraSiteTransfer H q (ginibrePreviousSite q) =
      ginibreVolterraSiteTransfer K q (ginibrePreviousSite q))
    (hWithin : ∀ a b : J, s b ≤ a → a ≤ b → ‖ginibreVolterraSiteTransfer K b a‖ ≤ B)
    (hAcross : ∀ q a : J, s (ginibrePreviousSite q) ≤ a → a < q →
      ‖ginibreVolterraSiteTransfer K q a‖ ≤ B) :
    let s₀ := crossoverVolterraDefectRefinedStart D s
    let P := Matrix.diagonal (fun i : I => (crossoverVolterraDefectScale H D i.1:ℂ))
    (∀ a q, ‖ginibreVolterraStateOutput H s₀ a q‖ ≤ B) ∧
    (∀ a, ∑ q, ‖ginibreVolterraStateOutput H s₀ a q‖^2 ≤ (Fintype.card F:ℝ)*B^2) ∧
    ginibreComplexFrobeniusSq (P*ginibreVolterraStateInput H s₀) ≤ (L:ℝ)*(Fintype.card F:ℝ)^2*B^2 ∧
    ginibreComplexFrobeniusSq (P*ginibreVolterraStateStep H s₀) ≤
      (((Finset.univ.filter (ginibreVolterraActiveStart s)).card + D.card:ℕ):ℝ)*(Fintype.card F:ℝ)^2*B^2 := by
  intro s₀ P
  have hS (i : J) : s i ≤ s₀ i := le_max_left _ _
  have hS₀ := crossoverVolterraDefectRefinedStart_le D s hStart
  have hCompare {a b : J} (ha : s₀ b ≤ a) (hab : a ≤ b) :
      ginibreVolterraSiteTransfer H b a = ginibreVolterraSiteTransfer K b a :=
    ginibreVolterraSiteTransfer_eq_of_adjacent_eq H K hH hK hab
      (fun q ha' hb => hEq q (notMem_of_crossoverVolterraDefectRefinedStart_le ha ha' hb))
  have hOut (b : J) (i j : F) : ‖ginibreVolterraSiteTransfer H b (s₀ b) i j‖ ≤ B :=
    (norm_ginibreVolterraSiteTransfer_entry_le H b (s₀ b) i j).trans
      (by rw [hCompare le_rfl (hS₀ b)]; exact hWithin _ _ (hS b) (hS₀ b))
  have hGood {q a : J} (ha : s₀ (ginibrePreviousSite q) ≤ a) (haq : a < q) (hq : q ∉ D) :
      ‖ginibreVolterraSiteTransfer H q a‖ ≤ B := by
    rw [ginibreVolterraSiteTransfer_eq_of_adjacent_eq H K hH hK haq.le (fun b hab hbq => by
      apply hEq b
      rcases hbq.eq_or_lt with he | hlt
      · simpa only [he] using hq
      · exact notMem_of_crossoverVolterraDefectRefinedStart_le ha hab (ginibrePreviousSite_le_of_lt hlt))]
    exact hAcross q a ((hS _).trans ha) haq
  have hBad {q a : J} (ha : s₀ (ginibrePreviousSite q) ≤ a) (haq : a < q) :
      ‖ginibreVolterraSiteTransfer H (ginibrePreviousSite q) a‖ ≤ B := by
    have hap := ginibrePreviousSite_le_of_lt haq
    rw [hCompare ha hap]
    exact hWithin _ _ ((hS _).trans ha) hap
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ginibreVolterraDefectScaledStateEnergy_le H hH s₀ D
    (crossoverVolterraDefectRefinedStart_monotone D s hs) hS₀ hB hOut
    (fun _ ha haq hq => hGood ha haq hq) (fun _ ha haq _ => hBad ha haq)
  refine ⟨h₁,h₂,h₃,h₄.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast card_crossoverVolterraDefectRefinedStart_le D s)
      (sq_nonneg _)) (sq_nonneg _)

end NHBandPoisson
