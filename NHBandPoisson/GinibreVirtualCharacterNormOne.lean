module

public import NHBandPoisson.GinibreIrreducibleCharacterOrthogonality

/-! The squared Haar norm of a virtual character is the sum of the
squares of its integer multiplicities. Norm one leaves one constituent. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [MeasurableMul G] [Measure.IsMulLeftInvariant μ]

theorem integral_ginibreSumIrreducibleCharacters_pair
    (c d : GinibreIrreducibleCharacter G →₀ ℤ) :
    (∫ g, ginibreSumIrreducibleCharacters G c g *
      star (ginibreSumIrreducibleCharacters G d g) ∂μ) =
      ∑ a ∈ c.support, (c a : ℂ) * (d a : ℂ) := by
  classical
  let F (a b : GinibreIrreducibleCharacter G) (g : G) :=
    ((c a : ℂ) * (d b : ℂ)) * (a.val g * star (b.val g))
  have hF (a b : GinibreIrreducibleCharacter G) : Continuous (F a b) :=
    continuous_const.mul ((continuous_ginibreIrreducibleCharacter a).mul
      (continuous_ginibreIrreducibleCharacter b).star)
  have hInt {f : G → ℂ} (h : Continuous f) : Integrable f μ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf (g : G) : ginibreSumIrreducibleCharacters G c g *
      star (ginibreSumIrreducibleCharacters G d g) =
        ∑ a ∈ c.support, ∑ b ∈ d.support, F a b g := by
    rw [ginibreSumIrreducibleCharacters_apply, ginibreSumIrreducibleCharacters_apply]
    simp only [star_sum, star_mul, star_intCast, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    unfold F
    ring
  simp_rw [hf]
  rw [integral_finsetSum _ (fun a _ ↦ hInt (continuous_finsetSum _ fun b _ ↦ hF a b))]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun b _ ↦ hInt (hF a b))]
  simp_rw [F, integral_const_mul, integral_ginibreIrreducibleCharacter_pair]
  by_cases ha : a ∈ d.support
  · rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb.symm]
    · exact fun h ↦ (h ha).elim
  · have ha0 := Finsupp.notMem_support_iff.mp ha
    rw [ha0, Int.cast_zero, mul_zero]
    apply Finset.sum_eq_zero
    intro b hb
    have hab : a ≠ b := fun h ↦ ha (h.symm ▸ hb)
    simp [hab]

private theorem exists_single_of_sum_int_sq_eq_one {A : Type*}
    (c : A →₀ ℤ) (h : ∑ a ∈ c.support, (c a)^2 = 1) :
    ∃ a, c = Finsupp.single a 1 ∨ c = Finsupp.single a (-1) := by
  classical
  have hs : c.support.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    simp [he] at h
  obtain ⟨a, ha⟩ := hs
  have hca := Finsupp.mem_support_iff.mp ha
  have haLe := Finset.single_le_sum (f := fun a ↦ (c a)^2) (fun b _ ↦ sq_nonneg (c b)) ha
  rw [h] at haLe
  have haSq : (c a)^2 = 1 := Int.sq_eq_one_of_sq_le_three (haLe.trans (by norm_num)) hca
  have herase := Finset.sum_erase_add _ (fun a ↦ (c a)^2) ha
  rw [h, haSq, add_eq_right] at herase
  have hzero (b : A) (hb : b ∈ c.support.erase a) : c b = 0 := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ sq_nonneg (c b))).mp herase b hb
    exact (mul_eq_zero.mp (by simpa only [pow_two] using hz)).elim id id
  have hsingle : c = Finsupp.single a (c a) := by
    ext b
    by_cases hb : b=a
    · subst b
      simp
    · rw [Finsupp.single_eq_of_ne hb]
      by_contra hcb
      exact hcb (hzero b (Finset.mem_erase.mpr ⟨hb,Finsupp.mem_support_iff.mpr hcb⟩))
  refine ⟨a, ?_⟩
  rcases sq_eq_one_iff.mp haSq with hp|hn
  · exact Or.inl (by simpa only [hp] using hsingle)
  · exact Or.inr (by simpa only [hn] using hsingle)

theorem exists_ginibreIrreducibleCharacter_of_virtual_normOne {f : G → ℂ}
    (hf : f ∈ ginibreVirtualUnitaryCharacterRing G)
    (hn : (∫ g, f g * star (f g) ∂μ)=1) :
    ∃ a : GinibreIrreducibleCharacter G, f=a.val ∨ f= -a.val := by
  obtain ⟨c, hc⟩ := exists_ginibreSumIrreducibleCharacters_of_virtual hf
  have hsum := integral_ginibreSumIrreducibleCharacters_pair μ c c
  rw [hc, hn] at hsum
  have hSq : ∑ a ∈ c.support, (c a)^2 = (1 : ℤ) := by
    exact_mod_cast (by simpa only [pow_two] using hsum.symm :
      ∑ a ∈ c.support, (c a : ℂ)^2 = (1:ℂ))
  obtain ⟨a, ha⟩ := exists_single_of_sum_int_sq_eq_one c hSq
  refine ⟨a, ?_⟩
  rcases ha with h|h
  · left
    rw [← hc, h, ginibreSumIrreducibleCharacters_single, one_zsmul]
  · right
    rw [← hc, h, ginibreSumIrreducibleCharacters_single, neg_one_zsmul]

end NHBandPoisson
