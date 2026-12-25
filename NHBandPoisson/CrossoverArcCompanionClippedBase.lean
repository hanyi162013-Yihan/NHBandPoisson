module

public import NHBandPoisson.CrossoverArcCompanionSpatialDefectRows
public import NHBandPoisson.CrossoverRankOneClippedInverseSums
public import NHBandPoisson.CrossoverArcCompanionRegularRadial

/-! The cut spatial base has uniform inverse row and column sums. Its
determinant costs the cut energies and the regular-site radial error. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

private theorem abs_sum_cut_le_of_sum_zero {l : ℕ} (D : Finset (Fin (l+1)))
    (b : Fin (l+1) → ℝ) (h : ∑ i, b i = 0) :
    |∑ i, crossoverCutScalarIncrements D b i| ≤ ∑ i∈D, |b i| := by
  have hs : (∑ i, crossoverCutScalarIncrements D b i) + ∑ i∈D, b i = 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ D) b] at h
    have hc : (∑ i, crossoverCutScalarIncrements D b i) = ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ D), b i := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ D <;> simp [crossoverCutScalarIncrements, hi]
    rw [hc, add_comm]
    simpa using h
  rw [show (∑ i, crossoverCutScalarIncrements D b i) = -(∑ i∈D, b i) by linarith, abs_neg]
  exact Finset.abs_sum_le_sum_abs _ _

theorem exists_crossoverArcSpatialCutBase_bounds :
    ∃ η C K : ℝ, 0 < η ∧ 0 < C ∧ 0 < K ∧ ∀ l : ℕ, 3 ≤ l+1 →
      ∀ (D : Finset (Fin (l+1))) (b y : Fin (l+1) → ℝ) (m : Fin (l+1) → ℂ)
      (t : ℝ), (∑ i, b i) = 0 → 0 ≤ t → t ≤ η →
      (∀ i ∉ D, |b i| ≤ η ∧ |y i| ≤ η) →
      (∀ i ∉ crossoverRankOneRadialDefectSites D, ‖m i - 1‖ ≤ t) →
      let b₀ := crossoverCutScalarIncrements D b
      let y₀ := crossoverCutScalarIncrements D y
      let A := crossoverRankOneRegularSiteEdge b₀ y₀ (crossoverArcDefectRadialField D m 1) 0
      let Γ := C*((∑ i∈D, |b i|) + (∑ i, (b₀ i)^2) + (∑ i, (y₀ i)^2) + ((l+1:ℕ):ℝ)*t)
      IsUnit A.det ∧ (∀ i, (∑ j, ‖A⁻¹ i j‖) ≤ K) ∧ (∀ j, (∑ i, ‖A⁻¹ i j‖) ≤ K) ∧
        ‖A.det/(ginibreFlatAugmentedSiteEdge (l+1) 0).det‖ ≤ Real.exp Γ := by
  obtain ⟨η₁,C,_,hη₁,hC,_,Hdet⟩ := exists_crossoverRankOneCutDeterminant_bounds (δ:=1) zero_lt_one
  obtain ⟨η₂,K,hη₂,hK,Hinv⟩ := exists_crossoverRankOneClippedSiteEdge_inverse_sums (δ:=1) zero_lt_one
  let η := min η₁ η₂
  have hη : 0 < η := lt_min hη₁ hη₂
  refine ⟨η,C,K,hη,hC,hK,?_⟩
  intro l hl D b y m t hb ht htη hsize hm b₀ y₀ A Γ
  let R := crossoverArcDefectRadialField D m 1
  have hcut (i : Fin (l+1)) : |b₀ i| ≤ η ∧ |y₀ i| ≤ η := by
    by_cases hi : i ∈ D
    · simp [b₀,y₀,crossoverCutScalarIncrements,hi,hη.le]
    · simpa [b₀,y₀,crossoverCutScalarIncrements,hi] using hsize i hi
  have hrad (i : Fin (l+1)) : ‖R i - 1‖ ≤ t := by
    by_cases hi : i ∈ crossoverRankOneRadialDefectSites D <;>
      simp [R,crossoverArcDefectRadialField,hi,ht,hm i]
  have ha : (1:ℝ) ≤ 1-‖(0:ℂ)‖^2 := by norm_num
  have hi := Hinv l hl 0 ha b₀ y₀ R (fun i ↦
    ⟨(hcut i).1.trans (min_le_right _ _), (hcut i).2.trans (min_le_right _ _),
      by simpa using (hrad i).trans (htη.trans (min_le_right η₁ η₂))⟩)
  obtain ⟨_,_,hd⟩ := Hdet l hl 0 ha b₀ y₀ R t ht (htη.trans (min_le_left _ _))
    (fun i ↦ ⟨(hcut i).1.trans (min_le_left _ _), (hcut i).2.trans (min_le_left _ _)⟩)
    (fun i ↦ by simpa using hrad i)
  let d := ginibreFlatAugmentedSiteEdge (l+1) 0
  have hd₀ : IsUnit d.det := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l 0 zero_lt_one ha).1
  have hA : A.det = (crossoverRankOneLocalGauged b₀ y₀ R 0).det :=
    Matrix.det_submatrix_equiv_self _ _
  have hflat : d.det = (ginibreRingGaugedAugmentedFlat l 1 0).det := by
    unfold d
    rw [← crossoverRankOneSiteEdgeEquiv_flat l 0,Matrix.det_submatrix_equiv_self]
  refine ⟨hi.1,hi.2.2.1,hi.2.2.2,?_⟩
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hd₀.ne_zero), mul_comm, hA]
  change _ ≤ ‖d.det‖*Real.exp Γ
  rw [hflat]
  refine hd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
  dsimp only [Γ]
  gcongr
  exact abs_sum_cut_le_of_sum_zero D b hb

end NHBandPoisson
