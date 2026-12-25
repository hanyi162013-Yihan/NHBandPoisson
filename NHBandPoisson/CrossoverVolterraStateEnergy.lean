module

public import NHBandPoisson.CrossoverVolterraStateSpace
public import NHBandPoisson.CrossoverRefinedVolterra

/-! The output and input use one local block per site. The transition
uses one local block per active cut. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {L : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
local notation "J" => Fin L
local notation "I" => J×F
local notation "M" => Matrix F F ℂ

omit [DecidableEq F] in
private theorem sum_sq_site_supported_le (u : I → ℂ) (q : J)
    {B : ℝ} (hu : ∀ i, ‖u (q,i)‖≤B) (hz : ∀ a : I, a.1≠q → u a=0) :
    ∑ a, ‖u a‖^2≤(Fintype.card F:ℝ)*B^2 := by
  rw [Fintype.sum_prod_type,Finset.sum_eq_single q]
  · calc
      _ ≤ ∑ _i : F, B^2 := Finset.sum_le_sum (fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hu i) 2)
      _ = _ := by simp [nsmul_eq_mul]
  · intro i _ hi
    simp [hz (i,_) hi]
  · simp

private theorem ginibreOneSiteInput_unique {s : J → J} (hs : Monotone s) {b q r : J}
    (hq : ginibreVolterraActiveStart s q) (hr : ginibreVolterraActiveStart s r)
    (hq₀ : s (ginibrePreviousSite q)≤b) (hq₁ : b<q)
    (hr₀ : s (ginibrePreviousSite r)≤b) (hr₁ : b<r) :
    q=r := by
  rcases lt_trichotomy q r with h|h|h
  · exact ((hq.1 ▸ (hs (ginibrePreviousSite_le_of_lt h)).trans hr₀).not_gt hq₁).elim
  · exact h
  · exact ((hr.1 ▸ (hs (ginibrePreviousSite_le_of_lt h)).trans hq₀).not_gt hr₁).elim

theorem ginibreVolterraScaledStateEnergy_le (H : J → M) (s : J → J) (t : J → ℂ) (hs : Monotone s)
    (hStart : ∀ i : J, s i ≤ i) {B : ℝ} (hB : 0≤B)
    (hOut : ∀ a i j, ‖ginibreVolterraSiteTransfer H a (s a) i j‖≤B)
    (hIn : ∀ {q b}, ginibreVolterraActiveStart s q → s (ginibrePreviousSite q)≤b → b<q →
      ∀ i j, ‖t q*ginibreVolterraSiteTransfer H q b i j‖≤B) :
    let P := Matrix.diagonal (fun i : I => t i.1)
    (∀ a q, ‖ginibreVolterraStateOutput H s a q‖≤B) ∧
    (∀ a, ∑ q, ‖ginibreVolterraStateOutput H s a q‖^2≤(Fintype.card F:ℝ)*B^2) ∧
    ginibreComplexFrobeniusSq (P*ginibreVolterraStateInput H s)≤
      (L:ℝ)*(Fintype.card F:ℝ)^2*B^2 ∧
    ginibreComplexFrobeniusSq (P*ginibreVolterraStateStep H s)≤
      ((Finset.univ.filter (ginibreVolterraActiveStart s)).card:ℝ)*(Fintype.card F:ℝ)^2*B^2 := by
  intro P
  have hOu (a q : I) : ‖ginibreVolterraStateOutput H s a q‖≤B := by
    unfold ginibreVolterraStateOutput
    split_ifs with h
    · simpa only [← h] using hOut a.1 a.2 q.2
    · simpa using hB
  refine ⟨hOu,?_,?_,?_⟩
  · intro a
    apply sum_sq_site_supported_le _ (s a.1) (fun i ↦ hOu a (s a.1,i))
    intro q hq
    simp [ginibreVolterraStateOutput,Ne.symm hq]
  · have hCol (b : I) : ∑ q, ‖(P*ginibreVolterraStateInput H s) q b‖^2≤(Fintype.card F:ℝ)*B^2 := by
      by_cases he : ∃ q, ginibreVolterraActiveStart s q ∧ s (ginibrePreviousSite q)≤b.1 ∧ b.1<q
      · obtain ⟨q,hq⟩ := he
        apply sum_sq_site_supported_le _ q
        · intro i
          simp only [P,Matrix.diagonal_mul,ginibreVolterraStateInput,hq]
          exact hIn hq.1 hq.2.1 hq.2.2 i b.2
        · intro r hr
          have hn : ¬ (ginibreVolterraActiveStart s r.1 ∧
              s (ginibrePreviousSite r.1)≤b.1 ∧ b.1<r.1) := by
            intro h
            exact hr (ginibreOneSiteInput_unique hs h.1 hq.1 h.2.1 h.2.2 hq.2.1 hq.2.2)
          simp only [P,Matrix.diagonal_mul,ginibreVolterraStateInput,hn,ite_false,mul_zero]
      · have hn (q : J) : ¬ (ginibreVolterraActiveStart s q ∧
            s (ginibrePreviousSite q)≤b.1 ∧ b.1<q) := fun h ↦ he ⟨q,h⟩
        simp only [P,Matrix.diagonal_mul,ginibreVolterraStateInput,hn,ite_false,mul_zero,norm_zero,zero_pow (by decide : (2:ℕ)≠0),
          Finset.sum_const_zero]
        positivity
    unfold ginibreComplexFrobeniusSq
    calc
      _ ≤ ∑ _b : I, (Fintype.card F:ℝ)*B^2 := Finset.sum_le_sum (fun b _ ↦ hCol b)
      _ = _ := by simp [Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]; ring
  · have hRow (q : I) :
        ∑ p, ‖(P*ginibreVolterraStateStep H s) q p‖^2≤
          if ginibreVolterraActiveStart s q.1 then (Fintype.card F:ℝ)*B^2 else 0 := by
      by_cases hq : ginibreVolterraActiveStart s q.1
      · simp only [hq,ite_true]
        let p := s (ginibrePreviousSite q.1)
        apply sum_sq_site_supported_le _ p
        · intro i
          simp only [P,Matrix.diagonal_mul,ginibreVolterraStateStep,hq,show s (ginibrePreviousSite q.1)=p from rfl,and_self,ite_true]
          exact hIn hq le_rfl ((hStart _).trans_lt (ginibrePreviousSite_lt hq.2)) q.2 i
        · intro t ht
          have hh : s (ginibrePreviousSite q.1)≠t.1 := Ne.symm ht
          simp only [P,Matrix.diagonal_mul,ginibreVolterraStateStep,hh,and_false,ite_false,mul_zero]
      · simp only [P,Matrix.diagonal_mul,ginibreVolterraStateStep,hq,false_and,ite_false,mul_zero,norm_zero,
          zero_pow (by decide : (2:ℕ)≠0),Finset.sum_const_zero]
        exact le_rfl
    unfold ginibreComplexFrobeniusSq
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ q : I, if ginibreVolterraActiveStart s q.1 then (Fintype.card F:ℝ)*B^2 else 0 :=
        Finset.sum_le_sum (fun q _ ↦ hRow q)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        change (∑ q : J, ∑ _i : F, if ginibreVolterraActiveStart s q then
          (Fintype.card F:ℝ)*B^2 else 0)=_
        simp only [Finset.sum_const,nsmul_eq_mul]
        simp_rw [mul_ite,mul_zero]
        rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
        ring

theorem ginibreVolterraStateEnergy_le (H : J → M) (s : J → J) (hs : Monotone s)
    (hStart : ∀ i : J, s i ≤ i) {B : ℝ} (hB : 0≤B)
    (hOut : ∀ a i j, ‖ginibreVolterraSiteTransfer H a (s a) i j‖≤B)
    (hIn : ∀ {q b}, ginibreVolterraActiveStart s q → s (ginibrePreviousSite q)≤b → b<q →
      ∀ i j, ‖ginibreVolterraSiteTransfer H q b i j‖≤B) :
    (∀ a q, ‖ginibreVolterraStateOutput H s a q‖≤B) ∧
    (∀ a, ∑ q, ‖ginibreVolterraStateOutput H s a q‖^2≤(Fintype.card F:ℝ)*B^2) ∧
    ginibreComplexFrobeniusSq (ginibreVolterraStateInput H s)≤
      (L:ℝ)*(Fintype.card F:ℝ)^2*B^2 ∧
    ginibreComplexFrobeniusSq (ginibreVolterraStateStep H s)≤
      ((Finset.univ.filter (ginibreVolterraActiveStart s)).card:ℝ)*(Fintype.card F:ℝ)^2*B^2 := by
  simpa only [Matrix.diagonal_one,Matrix.one_mul,one_mul] using
    ginibreVolterraScaledStateEnergy_le H s (fun _ => 1) hs hStart hB hOut
      (fun hq hb hbq i j => by simpa only [one_mul] using hIn hq hb hbq i j)

end NHBandPoisson
