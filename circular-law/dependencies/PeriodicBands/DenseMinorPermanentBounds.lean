module

public import PeriodicBands.FactorialVarianceWeights

/-! # The dense variance permanents all have exp(O(w)) weight -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem permanent_entrywise_constant_bounds {a : ℕ} (V : Matrix (Fin a) (Fin a) ℝ)
    {lo hi : ℝ} (hlo : 0 ≤ lo) (hV : ∀ i j, lo ≤ V i j ∧ V i j ≤ hi) :
    (a.factorial : ℝ) * lo ^ a ≤ V.permanent ∧ V.permanent ≤ (a.factorial : ℝ) * hi ^ a := by
  classical
  have hConst (t : ℝ) : (∑ _σ : Equiv.Perm (Fin a), ∏ _i : Fin a, t) = (a.factorial : ℝ) * t ^ a := by
    simp [Fintype.card_perm]
  constructor
  · rw [← hConst lo, Matrix.permanent]
    apply Finset.sum_le_sum
    intro σ _
    exact Finset.prod_le_prod₀ (fun _ _ => hlo) (fun i _ => (hV (σ i) i).1)
  · rw [← hConst hi, Matrix.permanent]
    apply Finset.sum_le_sum
    intro σ _
    exact Finset.prod_le_prod₀ (fun i _ => hlo.trans (hV (σ i) i).1) (fun i _ => (hV (σ i) i).2)

def denseMomentWeightCost (ell L : ℝ) : ℝ :=
  1 + |Real.log (ell ^ 2)| + |Real.log (L ^ 2)|

theorem denseMomentWeightCost_pos (ell L : ℝ) : 0 < denseMomentWeightCost ell L := by
  unfold denseMomentWeightCost
  positivity

theorem selected_noise_permanent_exponential_bounds {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L)
    {w : ℕ} (hw : 0 < w) (θ : Fin w → Fin w → ℝ)
    (hθ : ∀ i j, θ i j ∈ Set.Icc ell L) (I : Finset (Fin w)) (J : Set.powersetCard (Fin w) I.card) :
    Real.exp (-denseMomentWeightCost ell L * w) ≤
        (selectedVarianceMatrix (fun i j => θ i j ^ 2 / w) I J).permanent ∧
      (selectedVarianceMatrix (fun i j => θ i j ^ 2 / w) I J).permanent ≤
        Real.exp (denseMomentWeightCost ell L * w) := by
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hLower (i j : Fin w) : ell ^ 2 / w ≤ θ i j ^ 2 / w := by
    apply div_le_div_of_nonneg_right _ hwR.le
    exact (sq_le_sq₀ hell.le (hell.le.trans (hθ i j).1)).mpr (hθ i j).1
  have hUpper (i j : Fin w) : θ i j ^ 2 / w ≤ L ^ 2 / w := by
    apply div_le_div_of_nonneg_right _ hwR.le
    exact (sq_le_sq₀ (hell.le.trans (hθ i j).1) hL.le).mpr (hθ i j).2
  have hPerm := permanent_entrywise_constant_bounds
    (selectedVarianceMatrix (fun i j => θ i j ^ 2 / w) I J)
    (div_nonneg (sq_nonneg ell) hwR.le) (by
      intro i j
      simp only [selectedVarianceMatrix, Matrix.submatrix_apply]
      exact ⟨hLower _ _, hUpper _ _⟩)
  have hCard : I.card ≤ w := by simpa only [Fintype.card_fin] using Finset.card_le_univ I
  have hFactor := factorial_weight_uniform_bounds hell hL hw hCard
  constructor
  · apply le_trans _ (hFactor.1.trans hPerm.1)
    apply Real.exp_le_exp.mpr
    dsimp only [denseMomentWeightCost]
    nlinarith [abs_nonneg (Real.log (L ^ 2))]
  · apply (hPerm.2.trans hFactor.2).trans
    apply Real.exp_le_exp.mpr
    dsimp only [denseMomentWeightCost]
    nlinarith [abs_nonneg (Real.log (ell ^ 2))]

end PeriodicBands
