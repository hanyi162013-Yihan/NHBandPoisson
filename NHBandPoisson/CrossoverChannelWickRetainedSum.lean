module

public import NHBandPoisson.CrossoverChannelWickBlocks
public import NHBandPoisson.CrossoverWickBlockingLimit

/-! Normalized Wick sums over labeled cyclic sites and their
independent retained blocks. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "μ[" L "]" => Measure.pi (fun _ : Fin L × I ↦ gaussianReal 0 1)

def crossoverNormalizedChannelWickSumOn {L : ℕ} {K : Type*} (B : Finset K)
    (a : K → Fin 3 → ℕ) (b : K → Fin 3 → I) (c : K → ℝ)
    (S : Finset (Fin L)) (x : Fin L × I → ℝ) : ℝ :=
  (Real.sqrt L)⁻¹ * ∑ i ∈ S, ∑ j ∈ B, c j * crossoverChannelWickTriple (a j) (b j) i x

theorem memLp_crossoverNormalizedChannelWickSumOn {L : ℕ} {K : Type*} (B : Finset K)
    (a : K → Fin 3 → ℕ) (b : K → Fin 3 → I) (c : K → ℝ) (S : Finset (Fin L)) :
    MemLp (crossoverNormalizedChannelWickSumOn B a b c S) 2 μ[L] := by
  let u (p : Fin L × K) (r : Fin 3) := (((finRotate L).symm^(a p.2 r)) p.1, b p.2 r)
  have h := memLp_crossoverWickBlockPolynomial_two (S ×ˢ B) u (fun p ↦ c p.2)
  have he : crossoverNormalizedChannelWickSumOn B a b c S =
      fun x ↦ (Real.sqrt L)⁻¹ * crossoverWickBlockPolynomial (S ×ˢ B) u (fun p ↦ c p.2) x := by
    funext x
    simp only [crossoverNormalizedChannelWickSumOn, crossoverChannelWickTriple, crossoverWickBlockPolynomial,
      Finset.sum_product, u]
  rw [he]
  exact h.const_mul _

theorem integral_sq_crossoverNormalizedChannelWickSumOn_le {L : ℕ} {K : Type*} (B : Finset K)
    (a : K → Fin 3 → ℕ) (b : K → Fin 3 → I) (c : K → ℝ) (S : Finset (Fin L)) :
    (∫ x, (crossoverNormalizedChannelWickSumOn B a b c S x)^2 ∂μ[L]) ≤
      18 * ((S.card : ℝ)/L) * (∑ j ∈ B, |c j|)^2 := by
  let u (j : K) (r : Fin 3) : Fin L ↪ Fin L × I :=
    ⟨fun i ↦ (((finRotate L).symm^(a j r)) i, b j r),
      fun _ _ h ↦ ((finRotate L).symm^(a j r)).injective (congrArg Prod.fst h)⟩
  have h (x : Fin L × I → ℝ) : crossoverNormalizedChannelWickSumOn B a b c S x =
      (Real.sqrt L)⁻¹ * ∑ j ∈ B, c j * ∑ i ∈ S, crossoverWickTriple (fun r ↦ u j r i) x := by
    unfold crossoverNormalizedChannelWickSumOn
    congr 1
    simp only [Finset.mul_sum, crossoverChannelWickTriple, u]
    exact Finset.sum_comm
  simp_rw [h, mul_pow, integral_const_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg L)]
  refine (mul_le_mul_of_nonneg_left (integral_sq_crossoverWeightedWickSiteSum_le B u c S)
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
  ring

theorem integral_sq_crossoverNormalizedChannelWickSum_diff_le {L : ℕ} {K : Type*} (B : Finset K)
    (a : K → Fin 3 → ℕ) (b : K → Fin 3 → I) (c : K → ℝ) {T S : Finset (Fin L)} (hS : S ⊆ T) :
    (∫ x, (crossoverNormalizedChannelWickSumOn B a b c T x -
      crossoverNormalizedChannelWickSumOn B a b c S x)^2 ∂μ[L]) ≤
      18 * (((T \ S).card : ℝ)/L) * (∑ j ∈ B, |c j|)^2 := by
  have h (x : Fin L × I → ℝ) : crossoverNormalizedChannelWickSumOn B a b c T x -
      crossoverNormalizedChannelWickSumOn B a b c S x = crossoverNormalizedChannelWickSumOn B a b c (T \ S) x := by
    unfold crossoverNormalizedChannelWickSumOn
    rw [← mul_sub, ← Finset.sum_sdiff hS]
    ring
  simp_rw [h]
  exact integral_sq_crossoverNormalizedChannelWickSumOn_le B a b c _

def crossoverChannelWickBlockPolynomial {K : Type*} {kept gap : ℕ} (B : Finset K)
    (a : K → Fin 3 → ℕ) (b : K → Fin 3 → I) (c : K → ℝ)
    (x : Fin ((kept+gap) * Fintype.card I) → ℝ) : ℝ :=
  crossoverWickBlockPolynomial (Finset.univ ×ˢ B)
    (fun p : Fin kept × K ↦ fun r ↦ crossoverInnovationChannelIndex I (kept+gap)
      (crossoverWickBlockOffset p.1 (a p.2 r), b p.2 r)) (fun p ↦ c p.2) x

theorem crossoverRetainedChannelWickSum_eq_blocks {K : Type*} {L kept gap : ℕ}
    (B : Finset K) (a : K → Fin 3 → ℕ) (b : K → Fin 3 → I) (c : K → ℝ)
    (ha : ∀ j ∈ B, ∀ r, a j r ≤ gap) (x : ℕ → ℝ) :
    (∑ i ∈ crossoverRetainedWickSites L kept gap, ∑ j ∈ B,
      c j * crossoverChannelWickTriple (a j) (b j) i (crossoverFiniteChannelInnovations I L x)) =
    ∑ j : Fin (L/(kept+gap)), crossoverChannelWickBlockPolynomial (kept:=kept) (gap:=gap) B a b c
      (crossoverGaussianBlock ((kept+gap)*Fintype.card I) x j.val) := by
  rw [crossoverRetainedWickSites, Finset.sum_map, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [crossoverChannelWickBlockPolynomial, crossoverWickBlockPolynomial, Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun g hg ↦ congrArg (c g * ·) ?_
  rw [crossoverChannelWickTriple_retained j k (a g) (b g) (ha g hg) x]
  exact (crossoverWickTriple_embedding (crossoverInnovationChannelIndex I (kept+gap)).toEmbedding
    (fun r ↦ (crossoverWickBlockOffset k (a g r), b g r)) _).symm

end NHBandPoisson
