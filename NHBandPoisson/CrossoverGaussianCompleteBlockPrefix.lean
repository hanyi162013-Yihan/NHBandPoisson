module

public import NHBandPoisson.CrossoverGaussianCompleteBlockBridge
public import NHBandPoisson.CrossoverGaussianLinearCovariance
public import NHBandPoisson.QuadraticOpenBulkPrefixPath

/-! Replacing an open Gaussian prefix by complete blocks has
mean-square error at most one block divided by the cycle length. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

def crossoverCompleteBlockPrefixWeight (L d : ℕ) (t : unitInterval) (i : Fin L) : ℝ :=
  if i.val < d * crossoverBlockGridIndex L d t then 1 else 0

def crossoverCompleteBlockPrefixEval (L d : ℕ) (t : unitInterval) (x : Fin L → ℝ) : ℝ :=
  (Real.sqrt L)⁻¹ * ∑ i, crossoverCompleteBlockPrefixWeight L d t i * x i

def crossoverIidGaussianOpenGridEval (l : ℕ) (t : unitInterval) (x : Fin (l+1) → ℝ) : ℝ :=
  quadraticOpenInterpolatedPath l (Real.sqrt (l+1 : ℕ))⁻¹ (WithLp.toLp 2 x) t

theorem sum_sq_crossoverCompleteBlockPrefixWeight_error_le {L d : ℕ} (hd : 0 < d) (t : unitInterval) :
    (∑ i : Fin L, (quadraticRingPrefixWeight L (t : ℝ) i - crossoverCompleteBlockPrefixWeight L d t i)^2) ≤ d := by
  let a := d*crossoverBlockGridIndex L d t
  let U := (Finset.univ : Finset (Fin L)).filter (fun i ↦ a ≤ i.val ∧ i.val < a+d)
  let P := quadraticRingPrefixWeight L (t:ℝ)
  let R (i : Fin L) := P i - (if i.val < a then (1:ℝ) else 0)
  have ha := crossoverBlockGridIndex_bounds L hd t
  change (a:ℝ) ≤ (L:ℝ)*(t:ℝ) ∧ (L:ℝ)*(t:ℝ) < (a:ℝ)+(d:ℝ) at ha
  have hR₁ (i : Fin L) (hi : i.val<a) : P i=1 := by
    have hI : (i.val:ℝ)+1 ≤ (a:ℝ) := by exact_mod_cast hi
    have h : 1 ≤ (L:ℝ)*(t:ℝ)-(i.val:ℝ) := by linarith only [hI,ha.1]
    unfold P quadraticRingPrefixWeight
    rw [max_eq_right (zero_le_one.trans h), min_eq_left h]
  have hR₀ (i : Fin L) (hi : a+d ≤ i.val) : P i=0 := by
    have hI : (a:ℝ)+(d:ℝ) ≤ (i.val:ℝ) := by exact_mod_cast hi
    have h : (L:ℝ)*(t:ℝ)-(i.val:ℝ) ≤ 0 := by linarith only [hI,ha.2]
    unfold P quadraticRingPrefixWeight
    rw [max_eq_left h, min_eq_right zero_le_one]
  have hR (i : Fin L) : 0 ≤ R i ∧ R i ≤ 1 := by
    by_cases hi : i.val<a
    · simp [R, hi, hR₁ i hi]
    · simpa only [R, ite_eq_right hi, sub_zero] using
        And.intro (quadraticRingPrefixWeight_nonneg L (t:ℝ) i) (quadraticRingPrefixWeight_le_one L (t:ℝ) i)
  have hz (i : Fin L) (hi : i ∉ U) : R i = 0 := by
    by_cases hj : i.val<a
    · simp [R, hj, hR₁ i hj]
    · have hA : a+d ≤ i.val := le_of_not_gt fun h ↦ hi
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hj, h⟩)
      simp [R, hj, hR₀ i hA]
  have hCard : U.card ≤ d := by
    have h := Finset.card_le_card_of_injOn (s:=U) (t:=Finset.Ico a (a+d)) (Fin.val : Fin L → ℕ)
      (fun i hi ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2) Fin.val_injective.injOn
    simpa only [Nat.card_Ico, Nat.add_sub_cancel_left] using h
  change (∑ i, (R i)^2) ≤ _
  rw [← Finset.sum_subset (Finset.subset_univ U) (fun i _ hi ↦ by rw [hz i hi, zero_pow (by decide : (2:ℕ)≠0)])]
  calc
    _ ≤ ∑ _ ∈ U, (1:ℝ) := Finset.sum_le_sum fun i _ ↦ by
      simpa only [one_pow] using pow_le_pow_left₀ (hR i).1 (hR i).2 2
    _ = (U.card:ℝ) := by simp
    _ ≤ _ := by exact_mod_cast hCard

theorem integrable_and_integral_sq_crossoverIidGaussianOpenGridEval_sub_completeBlockPrefixEval_le
    {l d : ℕ} (hd : 0<d) (t : unitInterval) :
    let L := l+1
    let f (x : Fin L → ℝ) := (crossoverIidGaussianOpenGridEval l t x - crossoverCompleteBlockPrefixEval L d t x)^2
    Integrable f (crossoverGaussianBlockLaw L) ∧
    (∫ x, f x ∂crossoverGaussianBlockLaw L) ≤ (d:ℝ)/L := by
  intro L f
  let w (i : Fin L) := (Real.sqrt L)⁻¹ *
    (quadraticRingPrefixWeight L (t:ℝ) i - crossoverCompleteBlockPrefixWeight L d t i)
  let g := crossoverGaussianLinearScore w
  have hg : MemLp g 2 (crossoverGaussianBlockLaw L) := memLp_crossoverGaussianLinearScore_two _
  have hf : f = fun x ↦ (g x)^2 := by
    funext x
    unfold f g crossoverIidGaussianOpenGridEval crossoverCompleteBlockPrefixEval crossoverGaussianLinearScore
    rw [quadraticOpenInterpolatedPath_apply, ← mul_sub]
    congr 1
    simp only [w, mul_assoc, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    rw [show ∑ i : Fin L, x i * quadraticRingPrefixWeight L (t:ℝ) i =
      ∑ i : Fin L, quadraticRingPrefixWeight L (t:ℝ) i * x i from Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)]
  rw [hf]
  refine ⟨hg.integrable_sq, ?_⟩
  have hV : (∫ x, (g x)^2 ∂crossoverGaussianBlockLaw L) = ∑ i, (w i)^2 := by
    have h := variance_crossoverGaussianLinearScore w
    have h₀ : (∫ x, g x ∂crossoverGaussianBlockLaw L) = 0 := integral_crossoverGaussianLinearScore _
    change variance g (crossoverGaussianBlockLaw L) = _ at h
    rwa [variance_eq_sub hg, h₀, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero] at h
  rw [hV]
  simp only [w, mul_pow, ← Finset.mul_sum, inv_pow, Real.sq_sqrt (Nat.cast_nonneg L)]
  rw [← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (sum_sq_crossoverCompleteBlockPrefixWeight_error_le hd t) (Nat.cast_nonneg L)

theorem crossoverCompleteBlockPrefixEval_eq_block_sums (L : ℕ) {d : ℕ} (hd : 0<d)
    (t : unitInterval) (x : ℕ → ℝ) :
    crossoverCompleteBlockPrefixEval L d t (crossoverFiniteInnovations L x) =
      (Real.sqrt L)⁻¹ * ∑ j ∈ Finset.range (crossoverBlockGridIndex L d t),
        crossoverGaussianLinearScore (fun _ : Fin d ↦ 1) (crossoverGaussianBlock d x j) := by
  let a := d*crossoverBlockGridIndex L d t
  have ha : a ≤ L := by
    have h₁ : (a:ℝ) ≤ (L:ℝ)*(t:ℝ) := (crossoverBlockGridIndex_bounds L hd t).1
    have h₂ : (L:ℝ)*(t:ℝ) ≤ L := (mul_le_mul_of_nonneg_left t.property.2 (Nat.cast_nonneg _)).trans_eq (mul_one _)
    exact_mod_cast h₁.trans h₂
  unfold crossoverCompleteBlockPrefixEval crossoverCompleteBlockPrefixWeight crossoverFiniteInnovations
  change (Real.sqrt L)⁻¹ * (∑ i : Fin L, (if i.val<a then 1 else 0) * x i.val) = _
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i<a then x i else 0), ← Finset.sum_filter,
    sum_crossoverGaussianBlock_linear_unit]
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun hi ↦ ⟨hi.trans_le ha, hi⟩⟩

end NHBandPoisson
