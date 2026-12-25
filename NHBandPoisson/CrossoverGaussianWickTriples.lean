module

public import NHBandPoisson.CrossoverGaussianHermite
public import Mathlib.Data.Nat.Factorial.BigOperators

/-! Pairing bounds for the normalized cyclic sums of Wick triples of
independent innovations. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Equiv
open scoped BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def crossoverTripleMultiplicity (u : Fin 3 → I) (i : I) : Fin 4 :=
  ⟨(Finset.univ.filter fun j ↦ u j=i).card, by
    have h := Finset.card_filter_le (Finset.univ : Finset (Fin 3)) (fun j ↦ u j=i)
    simp only [Finset.card_univ,Fintype.card_fin] at h
    omega⟩

theorem sum_crossoverTripleMultiplicity (u : Fin 3 → I) :
    (∑ i, (crossoverTripleMultiplicity u i).val) = 3 := by
  simp only [crossoverTripleMultiplicity]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

def crossoverWickTriple (u : Fin 3 → I) (x : I → ℝ) : ℝ :=
  ∏ i, crossoverWickHermite (crossoverTripleMultiplicity u i) (x i)

theorem integrable_crossoverWickTriple_mul (u v : Fin 3 → I) :
    Integrable (fun x : I → ℝ ↦ crossoverWickTriple u x*crossoverWickTriple v x)
      (Measure.pi (fun _ : I ↦ gaussianReal 0 1)) := by
  unfold crossoverWickTriple
  simp_rw [← Finset.prod_mul_distrib]
  exact Integrable.fintype_prod (fun i ↦ integrable_crossoverWickHermite_mul _ _)

theorem integral_crossoverWickTriple_mul_nonneg_le (u v : Fin 3 → I) :
    let t := ∫ x : I → ℝ, crossoverWickTriple u x*crossoverWickTriple v x
      ∂Measure.pi (fun _ : I ↦ gaussianReal 0 1)
    0 ≤ t ∧ t ≤ 6 := by
  intro t
  unfold t crossoverWickTriple
  rw [integral_crossoverWickHermite_prod_mul]
  split
  · constructor
    · exact Finset.prod_nonneg fun _ _ ↦ by positivity
    · have h := Nat.prod_factorial_dvd_factorial_sum Finset.univ
        (fun i ↦ (crossoverTripleMultiplicity u i).val)
      rw [sum_crossoverTripleMultiplicity] at h
      have hN : (∏ i, (crossoverTripleMultiplicity u i).val.factorial) ≤ 6 :=
        Nat.le_of_dvd (by decide : 0 < Nat.factorial 3) h
      exact_mod_cast hN
  · exact ⟨le_rfl,by norm_num⟩

theorem integral_crossoverWickTriple_mul_eq_zero_of_missing (u v : Fin 3 → I)
    (j : Fin 3) (h : ∀ k : Fin 3, v k ≠ u j) :
    (∫ x : I → ℝ, crossoverWickTriple u x*crossoverWickTriple v x
      ∂Measure.pi (fun _ : I ↦ gaussianReal 0 1)) = 0 := by
  unfold crossoverWickTriple
  rw [integral_crossoverWickHermite_prod_mul,ite_eq_right]
  intro hEq
  have hVal := congrArg (fun r : I → Fin 4 ↦ (r (u j)).val) hEq
  have hp : 0 < (crossoverTripleMultiplicity u (u j)).val := by
    change 0 < (Finset.univ.filter fun k ↦ u k = u j).card
    exact Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have hZero : (crossoverTripleMultiplicity v (u j)).val = 0 := by
    change (Finset.univ.filter fun k ↦ v k = u j).card = 0
    exact Finset.card_filter_eq_zero_iff.mpr (fun k _ ↦ h k)
  rw [hVal,hZero] at hp
  exact (lt_irrefl _ hp)

def crossoverShiftedWickTriple (e : Equiv.Perm I) (a : Fin 3 → ℕ) (i : I) (x : I → ℝ) : ℝ :=
  crossoverWickTriple (fun j ↦ (e^(a j)) i) x

/-- For each translation of the first triple, at most three
translations of the second triple match even its first coordinate. -/
theorem sum_crossoverShiftedWickTriple_covariance_le (e : Equiv.Perm I)
    (a b : Fin 3 → ℕ) (i : I) :
    (∑ j, ∫ x : I → ℝ, crossoverShiftedWickTriple e a i x*crossoverShiftedWickTriple e b j x
      ∂Measure.pi (fun _ : I ↦ gaussianReal 0 1)) ≤ 18 := by
  let u : Fin 3 → I := fun k ↦ (e^(a k)) i
  let v (j : I) : Fin 3 → I := fun k ↦ (e^(b k)) j
  let M (j : I) := ∫ x : I → ℝ, crossoverWickTriple u x*crossoverWickTriple (v j) x
    ∂Measure.pi (fun _ : I ↦ gaussianReal 0 1)
  let S := (Finset.univ : Finset (Fin 3)).image (fun k ↦ (e^(b k)).symm (u 0))
  have hCard : S.card ≤ 3 := Finset.card_image_le.trans_eq (by simp)
  have hOut (j : I) (hj : j ∉ S) : M j=0 := by
    apply integral_crossoverWickTriple_mul_eq_zero_of_missing u (v j) 0
    intro k hk
    apply hj
    exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,(Equiv.symm_apply_eq _).mpr hk.symm⟩
  change (∑ j, M j) ≤ _
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ hOut j hj)]
  calc
    _ ≤ ∑ _ ∈ S, (6:ℝ) :=
      Finset.sum_le_sum fun j _ ↦ (integral_crossoverWickTriple_mul_nonneg_le u (v j)).2
    _ = (S.card:ℝ)*6 := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ 18 := by
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hCard : (S.card:ℝ) ≤ 3) (by norm_num)).trans_eq
        (by norm_num)

def crossoverNormalizedShiftedWickSum (e : Equiv.Perm I) (a : Fin 3 → ℕ) (x : I → ℝ) : ℝ :=
  (Real.sqrt (Fintype.card I))⁻¹ * ∑ i, crossoverShiftedWickTriple e a i x

theorem integral_sq_crossoverNormalizedShiftedWickSum_le (e : Equiv.Perm I) (a : Fin 3 → ℕ) :
    (∫ x : I → ℝ, (crossoverNormalizedShiftedWickSum e a x)^2
      ∂Measure.pi (fun _ : I ↦ gaussianReal 0 1)) ≤ 18 := by
  let μ := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
  let f (i : I) := crossoverShiftedWickTriple e a i
  let n := Fintype.card I
  have hInt (i j : I) : Integrable (fun x ↦ f i x*f j x) μ :=
    integrable_crossoverWickTriple_mul _ _
  have hSum : (∫ x, (∑ i, f i x)^2 ∂μ) ≤ (n:ℝ)*18 := by
    simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hInt i j))]
    simp_rw [integral_finsetSum _ (fun j _ ↦ hInt _ j)]
    refine (Finset.sum_le_sum (fun i _ ↦ sum_crossoverShiftedWickTriple_covariance_le e a a i)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change (∫ x, ((Real.sqrt (n:ℝ))⁻¹ * ∑ i, f i x)^2 ∂μ) ≤ _
  simp_rw [mul_pow,integral_const_mul,inv_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [← div_eq_inv_mul]
  by_cases hn : n=0
  · simp [hn]
  · exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr
      (hSum.trans_eq (mul_comm _ _))

end NHBandPoisson
