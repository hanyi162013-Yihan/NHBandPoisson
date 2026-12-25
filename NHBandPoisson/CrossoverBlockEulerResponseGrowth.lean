module

public import NHBandPoisson.CrossoverBlockEulerPathTest
public import NHBandPoisson.GinibreExtensiveDeterminantBound

/-! The response determinant grows at most exponentially in the norm
of the augmented coefficient path, uniformly in the finite meshes. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {r : ℕ} [NeZero r]
local notation "F" => Fin r
local notation "M" => Matrix F F ℂ
local notation "N" => Matrix (F⊕F) (F⊕F) ℂ
local notation "PC" => C(unitInterval,M)

omit [NeZero r] in
private theorem norm_det_le_euler_entry_bound (B : M) {b : ℝ}
    (hB : ∀ i j,‖B i j‖≤b) : ‖B.det‖≤(r.factorial:ℝ)*b^r := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm F,b^r := by
      apply Finset.sum_le_sum
      intro p _
      have h : ‖∏ j,B (p j) j‖≤b^r := by
        rw [norm_prod]
        calc
          _ ≤ ∏ _ : F,b := Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hB _ _)
          _ = _ := by simp
      rcases Int.units_eq_one_or (Equiv.Perm.sign p) with hp|hp
      · simpa only [hp,one_smul] using h
      · simpa [hp,Units.smul_def] using h
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

theorem norm_crossoverBlockEulerSampledDeterminant_le (n : ℕ) (C E : PC) :
    ‖crossoverBlockEulerSampledDeterminant n C E‖≤
      (r.factorial:ℝ)*Real.exp ((r:ℝ)*‖crossoverBlockEulerAugmentedPath C E‖) := by
  let A := crossoverBlockEulerAugmentedPath C E
  let K := crossoverBlockEulerSample n A
  let U := crossoverBlockEuler K
  have h : ‖U (n+1)‖≤Real.exp ‖A‖ := by
    have h' := norm_crossoverArcEuler_le U K (n+1) (c:=‖A‖/(n+1:ℝ)) rfl
      (fun j _ ↦ ?_) (fun j _ ↦ rfl)
    · convert h' using 2
      push_cast
      field_simp [show (n+1:ℝ)≠0 by positivity]
    · unfold K crossoverBlockEulerSample
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]
      calc
        _ ≤ (1/(n+1:ℝ))*‖A‖ := mul_le_mul_of_nonneg_left (A.norm_coe_le_norm _) (by positivity)
        _ = _ := by ring
  rw [crossoverBlockEulerSampledDeterminant_eq_augmented]
  refine (norm_det_le_euler_entry_bound _ (b:=Real.exp ‖A‖) (fun i j ↦ ?_)).trans_eq ?_
  · exact (norm_entry_le_ginibreL2OperatorNorm (U (n+1)) (.inr i) (.inl j)).trans h
  · rw [← Real.exp_nat_mul]

theorem norm_crossoverBlockEulerResponseDeterminant_le (C E : PC) :
    ‖crossoverBlockEulerResponseDeterminant C E‖≤
      (r.factorial:ℝ)*Real.exp ((r:ℝ)*‖crossoverBlockEulerAugmentedPath C E‖) := by
  apply le_of_tendsto
    (tendsto_crossoverBlockEulerSampledDeterminant_response id tendsto_id
      (fun _ ↦ (C,E)) (C,E) tendsto_const_nhds).norm
  exact Eventually.of_forall fun n ↦ norm_crossoverBlockEulerSampledDeterminant_le n C E

end NHBandPoisson
