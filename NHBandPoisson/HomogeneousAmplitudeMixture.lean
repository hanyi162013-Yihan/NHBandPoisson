module

public import NHBandPoisson.PositiveAmplitudeForms
public import NHBandPoisson.NonnegativeLogConvex

/-! The amplitude Gram terms have a common degree in the neighborhood masses. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Pairwise covariance terms padded to the empirical-mean degree, together
with the empirical-mean terms. -/
abbrev AmplitudeGramTerm (I : Type*) (d : ℕ) :=
  ((I × I × I) × (Fin (d - 2) → I)) ⊕ (Fin d → I)

/-- The fixed Gram vector belonging to a term. -/
noncomputable def amplitudeGramVector {d : ℕ} (b k : I) (z : ℂ) :
    AmplitudeGramTerm I d → I → ℂ
  | .inl (⟨_, i, j⟩, _) => pinnedAmplitudeSiteBasis b i - pinnedAmplitudeSiteBasis b j
  | .inr f => drawVectorAverage (amplitudeDrawVector b k z) f

/-- The correction to a pairwise term, depending on the chosen own-block slot. -/
noncomputable def amplitudeGramCorrection {d : ℕ} (k j : I) (ν : ℝ) (z : ℂ) : ℝ :=
  if j = k then 1 - ν * ‖z‖ ^ 2 / (d : ℝ) else 1

/-- The homogeneous weight of a Gram term evaluated on a vector of masses. -/
noncomputable def amplitudeGramWeight {d : ℕ} (k : I) (ν : ℝ) (z : ℂ) (p : I → ℝ) :
    AmplitudeGramTerm I d → ℝ
  | .inl (⟨j, i, l⟩, f) => ((1 / 2 : ℝ) * amplitudeGramCorrection (d := d) k j ν z) *
      p j * p i * p l * drawProductWeight p f
  | .inr f => ν * p k * drawProductWeight p f

/-- The row is a finite Gram mixture with all mass weights of degree `d+1`. -/
theorem amplitudeSiteMoment_eq_homogeneousGramSum
    {d : ℕ} (hd : 2 ≤ d) (b k : I) (ν : ℝ) (z : ℂ) (p : I → ℝ) (hp : ∑ i, p i = 1) :
    amplitudeSiteMoment b k p (ν * p k) z =
      ∑ t : AmplitudeGramTerm I d, amplitudeGramWeight k ν z p t •
        Matrix.vecMulVec (amplitudeGramVector b k z t) (star (amplitudeGramVector b k z t)) := by
  let U (i l : I) := pinnedAmplitudeSiteBasis b i - pinnedAmplitudeSiteBasis b l
  let D (i l : I) := Matrix.vecMulVec (U i l) (star (U i l))
  let c (j : I) := amplitudeGramCorrection (d := d) k j ν z
  let v (f : Fin d → I) := drawVectorAverage (amplitudeDrawVector b k z) f
  have hc : (∑ j, c j * p j) =
      (∑ j ∈ Finset.univ.erase k, p j) + (1 - ν * ‖z‖ ^ 2 / (d : ℝ)) * p k := by
    rw [← Finset.sum_erase_add _ (fun j ↦ c j * p j) (Finset.mem_univ k)]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      simp only [c, amplitudeGramCorrection, (Finset.mem_erase.mp hj).1, ite_false, one_mul]
    · simp only [c, amplitudeGramCorrection, ite_true]
  have hleft (j i l : I) :
      (∑ f : Fin (d - 2) → I,
        amplitudeGramWeight k ν z p (Sum.inl ((j, i, l), f) : AmplitudeGramTerm I d) • D i l) =
      (c j * p j) • (((1 / 2 : ℝ) * p i * p l) • D i l) := by
    simp only [amplitudeGramWeight, ← Finset.sum_smul, ← Finset.mul_sum,
      sum_drawProductWeight (d - 2) p hp, mul_one, smul_smul]
    congr 1
    change (1 / 2 : ℝ) * c j * p j * p i * p l = _
    ring
  rw [amplitudeSiteMoment_eq_positive_gram_sums b k p hp ν z (by omega : 0 < d)]
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  change ((∑ j ∈ Finset.univ.erase k, p j) + (1 - ν * ‖z‖ ^ 2 / (d : ℝ)) * p k) •
      (∑ i, ∑ l, ((1 / 2 : ℝ) * p i * p l) • D i l) +
      (ν * p k) • (∑ f, drawProductWeight p f • Matrix.vecMulVec (v f) (star (v f))) =
    (∑ j, ∑ i, ∑ l, ∑ f : Fin (d - 2) → I,
      amplitudeGramWeight k ν z p (Sum.inl ((j, i, l), f) : AmplitudeGramTerm I d) • D i l) +
      ∑ f : Fin d → I, (ν * p k * drawProductWeight p f) • Matrix.vecMulVec (v f) (star (v f))
  rw [← hc]
  congr 1
  · simp only [hleft, Finset.sum_smul, Finset.smul_sum]
    calc
      _ = ∑ i, ∑ j, ∑ l, (c j * p j) • (((1 / 2 : ℝ) * p i * p l) • D i l) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_comm
  · simp only [Finset.smul_sum, smul_smul]

omit [Fintype I] in
/-- Scaling the masses scales every Gram weight by the same power. -/
theorem amplitudeGramWeight_smul {d : ℕ} (hd : 2 ≤ d) (k : I)
    (ν : ℝ) (z : ℂ) (p : I → ℝ) (r : ℝ) (t : AmplitudeGramTerm I d) :
    amplitudeGramWeight k ν z (fun j ↦ r * p j) t =
      r ^ (d + 1) * amplitudeGramWeight k ν z p t := by
  have hh (m : ℕ) (f : Fin m → I) :
      drawProductWeight (fun j ↦ r * p j) f = r ^ m * drawProductWeight p f := by
    simp only [drawProductWeight, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rcases t with ⟨⟨j, i, l⟩, f⟩ | f
  · simp only [amplitudeGramWeight, hh]
    rw [show d + 1 = 3 + (d - 2) by omega, pow_add]
    ring
  · simp only [amplitudeGramWeight, hh, pow_succ]
    ring

omit [Fintype I] in
/-- Nonnegative Gram weights preserve multiplicative midpoint convexity of
the raw mass coordinates. -/
theorem amplitudeGramWeight_logConvex {E : Type*} [AddCommGroup E] {d : ℕ} (hd : 0 < d)
    (k : I) (ν : ℝ) (hν₀ : 0 ≤ ν) (hν : ν ≤ (d : ℝ)) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (p : E → I → ℝ) (hp : ∀ j, NonnegativeMidpointLogConvex (fun x ↦ p x j))
    (t : AmplitudeGramTerm I d) :
    NonnegativeMidpointLogConvex (fun x ↦ amplitudeGramWeight k ν z (p x) t) := by
  have hdraw {m : ℕ} (f : Fin m → I) :
      NonnegativeMidpointLogConvex (fun x ↦ drawProductWeight (p x) f) :=
    NonnegativeMidpointLogConvex.prod _ _ fun i _ ↦ hp (f i)
  have hc (j : I) : 0 ≤ amplitudeGramCorrection (d := d) k j ν z := by
    unfold amplitudeGramCorrection
    split_ifs
    · apply sub_nonneg.mpr
      apply (div_le_one (by exact_mod_cast hd : (0 : ℝ) < d)).mpr
      exact (mul_le_of_le_one_right hν₀ (by nlinarith only [hz, norm_nonneg z])).trans hν
    · exact zero_le_one
  rcases t with ⟨⟨j, i, l⟩, f⟩ | f
  · exact ((((NonnegativeMidpointLogConvex.const (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (hc j))).mul
      (hp j)).mul (hp i)).mul (hp l)).mul (hdraw f)
  · exact ((NonnegativeMidpointLogConvex.const hν₀).mul (hp k)).mul (hdraw f)

end NHBandPoisson
