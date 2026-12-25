module

public import NHBandPoisson.GinibreSchurNormTest
public import NHBandPoisson.GinibreLocalPerturbedInverse

/-! A finite site bandwidth converts entrywise perturbations into operator-norm perturbations. -/

@[expose] public noncomputable section

open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem sum_ginibrePeriodicBandWeights_le
    {ℓ : ℕ} [NeZero ℓ] (i : Fin ℓ) (r : ℕ) (f : Fin ℓ × J → ℝ) {e : ℝ} (he : 0≤e)
    (h : ∀ j, f j≤e) (hBand : ∀ j, r<cyclicBlockDistance i j.1 → f j=0) :
    (∑ j, f j)≤(2*(r:ℝ)+1)*(Fintype.card J:ℝ)*e := by
  let s := cyclicBlockBall i r
  have hs : (∑ p ∈ s, ∑ j : J, f (p,j))=(∑ p : Fin ℓ, ∑ j : J, f (p,j)) := by
    apply Finset.sum_subset (Finset.subset_univ s)
    intro p _ hp
    refine Finset.sum_eq_zero fun j _ ↦ hBand (p,j) ?_
    exact lt_of_not_ge fun h ↦ hp (mem_cyclicBlockBall.mpr h)
  rw [Fintype.sum_prod_type,← hs]
  calc
    _ ≤ ∑ p ∈ s, ∑ _ : J, e :=
      Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun j _ ↦ h (p,j)
    _ = (s.card:ℝ)*((Fintype.card J:ℝ)*e) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast card_cyclicBlockBall_le i r

theorem l2_norm_ginibrePeriodicBand_le
    {ℓ : ℕ} [NeZero ℓ] {r : ℕ} (A : Matrix (Fin ℓ × J) (Fin ℓ × J) ℂ)
    (hBand : ginibreBandedWithin (fun i j ↦ cyclicBlockDistance i.1 j.1) r A)
    {e : ℝ} (he : 0≤e) (h : ∀ i j, ‖A i j‖≤e) :
    ‖A‖≤(2*(r:ℝ)+1)*(Fintype.card J:ℝ)*e := by
  let K := (2*(r:ℝ)+1)*(Fintype.card J:ℝ)*e
  have hK : 0≤K := by unfold K; positivity
  have hR (i : Fin ℓ × J) : (∑ j, ‖A i j‖)≤K :=
    sum_ginibrePeriodicBandWeights_le (J:=J) i.1 r (fun j ↦ ‖A i j‖) he
      (h i) (fun j hh ↦ by rw [hBand i j hh,norm_zero])
  have hC (j : Fin ℓ × J) : (∑ i, ‖A i j‖)≤K :=
    sum_ginibrePeriodicBandWeights_le (J:=J) j.1 r (fun i ↦ ‖A i j‖) he
      (fun i ↦ h i j) (fun i hh ↦ by
        rw [cyclicBlockDistance_comm] at hh
        rw [hBand i j hh,norm_zero])
  exact (l2_norm_le_ginibreComplexSchurTest A hK hK hR hC).trans_eq
    (by rw [← pow_two,Real.sqrt_sq hK])

end NHBandPoisson
