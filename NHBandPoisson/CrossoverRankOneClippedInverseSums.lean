module

public import NHBandPoisson.CrossoverRankOneRegularInverseSums
public import NHBandPoisson.CrossoverRankOneGaugedRowSupport
public import NHBandPoisson.CrossoverMatrixInverseSums

/-! Clipping the scalar increments can change their winding. The
regular inverse sums persist by a direct sparse perturbation bound. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "I" => J × (Fin 1 × Fin 1)
local notation "S" => I⊕I
local notation "next" => finRotate (l+1)
local notation "prev" => Equiv.symm (finRotate (l+1))

private theorem crossoverRankOneLocalGauged_flat (a : ℂ) :
    crossoverRankOneLocalGauged (l:=l) 0 0 (fun _ ↦ ((1-‖a‖^2:ℝ):ℂ)) a =
      ginibreRingGaugedAugmentedFlat l 1 a := by
  unfold ginibreRingGaugedAugmentedFlat crossoverRankOneLocalGauged
  rw [← crossoverLocalGaugedAugmented_eq]
  congr 1 <;> funext i <;> simp [ginibreRingRelativeUnitary,crossoverRankOneScalarMatrix]

private theorem crossoverRankOneRegularSiteEdge_flat (a : ℂ) :
    crossoverRankOneRegularSiteEdge (l:=l) 0 0 (fun _ ↦ ((1-‖a‖^2:ℝ):ℂ)) a =
      ginibreFlatAugmentedSiteEdge (l+1) a := by
  unfold crossoverRankOneRegularSiteEdge
  rw [crossoverRankOneLocalGauged_flat,crossoverRankOneSiteEdgeEquiv_flat]

set_option maxHeartbeats 2000000 in
private theorem crossoverRankOneRegularSiteEdge_sub_flat_sums_le (b y : J→ℝ)
    (R : J→ℂ) (a : ℂ) :
    let D := crossoverRankOneRegularSiteEdge b y R a-ginibreFlatAugmentedSiteEdge (l+1) a
    (∀ i, (∑ j,‖D i j‖)≤6*‖D‖) ∧ (∀ j, (∑ i,‖D i j‖)≤6*‖D‖) := by
  intro D
  let A := crossoverRankOneLocalGauged b y R a-ginibreRingGaugedAugmentedFlat l 1 a
  let e := crossoverRankOneSiteEdgeEquiv l
  have hD : D=A.submatrix e e := by
    unfold D A e crossoverRankOneRegularSiteEdge
    rw [← crossoverRankOneSiteEdgeEquiv_flat l a]
    rfl
  have hNorm : ‖D‖=‖A‖ := by rw [hD,ginibreL2OperatorNorm_submatrix_equiv]
  let s (i : S) := ginibreRingAugmentedSite i
  have hZero (i j : S) (h₀ : s j≠s i) (h₁ : s j≠next (s i)) (h₂ : s j≠prev (s i)) :
      A i j=0 := by
    unfold A
    rw [← crossoverRankOneLocalGauged_flat,
      Matrix.sub_apply,crossoverRankOneLocalGauged_entry_eq_zero_of_nonadjacent b y R a i j h₀ h₁ h₂,
      crossoverRankOneLocalGauged_entry_eq_zero_of_nonadjacent 0 0 _ a i j h₀ h₁ h₂,sub_zero]
  have hSum (i : S) (g : S→ℝ) (hg : ∀ j, g j≤‖A‖)
      (hOut : ∀ j, s j≠s i → s j≠next (s i) → s j≠prev (s i) → g j=0) :
      (∑ j,g j)≤6*‖A‖ := by
    let P : Finset J := {s i,prev (s i),next (s i)}
    let K := P ×ˢ (Finset.univ : Finset (Fin 1 × Fin 1))
    let T := K.disjSum K
    have hP : P.card≤3 := (Finset.card_insert_le _ _).trans (by
      have h := Finset.card_insert_le (prev (s i)) ({next (s i)}:Finset J)
      simp only [Finset.card_singleton] at h
      omega)
    have hT : T.card≤6 := by
      simp only [T,K,Finset.card_disjSum,Finset.card_product,Finset.card_univ,Fintype.card_prod,
        Fintype.card_fin,mul_one]
      omega
    have hRest : (∑ j∈T,g j)=∑ j,g j := by
      apply Finset.sum_subset (Finset.subset_univ T)
      intro j _ hj
      have h : s j∉P := by cases j <;> simpa [T,K,s,ginibreRingAugmentedSite] using hj
      simp only [P,Finset.mem_insert,Finset.mem_singleton,not_or] at h
      exact hOut j h.1 h.2.2 h.2.1
    rw [← hRest]
    calc
      _ ≤ ∑ _ ∈ T,‖A‖ := Finset.sum_le_sum (fun j _ ↦ hg j)
      _ = (T.card:ℝ)*‖A‖ := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (norm_nonneg _)
  have hRow (i : S) : (∑ j,‖A i j‖)≤6*‖A‖ :=
    hSum i (fun j ↦ ‖A i j‖) (norm_entry_le_ginibreL2OperatorNorm A i)
      (fun j h₀ h₁ h₂ ↦ by rw [hZero i j h₀ h₁ h₂,norm_zero])
  have hCol (i : S) : (∑ j,‖A j i‖)≤6*‖A‖ := by
    apply hSum i _ (fun j ↦ norm_entry_le_ginibreL2OperatorNorm A j i)
    intro j h₀ h₁ h₂
    have hf : s i≠next (s j) := fun h ↦ h₂
      (by simpa only [Equiv.symm_apply_apply] using (congrArg prev h).symm)
    have hb : s i≠prev (s j) := fun h ↦ h₁
      (by simpa only [Equiv.apply_symm_apply] using (congrArg next h).symm)
    rw [hZero j i h₀.symm hf hb,norm_zero]
  rw [hNorm,hD]
  refine ⟨?_,?_⟩
  · intro i
    exact (e.sum_comp fun j ↦ ‖A (e i) j‖).trans_le (hRow (e i))
  · intro j
    exact (e.sum_comp fun i ↦ ‖A i (e j)‖).trans_le (hCol (e j))

set_option maxHeartbeats 1900000 in
theorem exists_crossoverRankOneClippedSiteEdge_inverse_sums {δ : ℝ} (hδ : 0<δ) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ l : ℕ, 3≤l+1 → ∀ a : ℂ, δ≤1-‖a‖^2 →
      ∀ (b y : Fin (l+1)→ℝ) (R : Fin (l+1)→ℂ),
      (∀ i, |b i|≤ε ∧ |y i|≤ε ∧ ‖R i-((1-‖a‖^2:ℝ):ℂ)‖≤ε) →
      let D := crossoverRankOneRegularSiteEdge b y R a
      IsUnit D.det ∧ ‖D⁻¹‖≤C ∧
        (∀ i, (∑ j,‖D⁻¹ i j‖)≤C) ∧ (∀ j, (∑ i,‖D⁻¹ i j‖)≤C) := by
  obtain ⟨ε₀,K,hε₀,hK,HI⟩ := exists_crossoverRankOneRegularSiteEdge_inverse_sums hδ
  obtain ⟨L,hL,HD⟩ := exists_crossoverRankOneRegularSiteEdge_norm_sub_flat_le
  let ε := min (1/48:ℝ) (12*K*L)⁻¹
  have hε : 0<ε := lt_min (by norm_num) (by positivity)
  refine ⟨ε,2*K,hε,by positivity,?_⟩
  intro l hl a ha b y R hLocal D
  let D₀ := ginibreFlatAugmentedSiteEdge (l+1) a
  have h00 (i : Fin (l+1)) : |(0:ℝ)|≤ε₀ ∧ |(0:ℝ)|≤ε₀ ∧
      ‖((1-‖a‖^2:ℝ):ℂ)-((1-‖a‖^2:ℝ):ℂ)‖≤ε₀ := by simp [hε₀.le]
  have hInv := HI l a ha 0 0 (fun _ ↦ ((1-‖a‖^2:ℝ):ℂ)) 0 (by simp) h00
  dsimp only at hInv
  rw [crossoverRankOneRegularSiteEdge_flat] at hInv
  obtain ⟨hD₀,_,hRow,hCol⟩ := hInv
  have ha' : ‖a‖^2≤1 := by linarith only [ha,hδ]
  have hD := HD l hl a ha' b y R hε.le (min_le_left _ _) hLocal
  have hSum := crossoverRankOneRegularSiteEdge_sub_flat_sums_le b y R a
  have hT : K*(6*(L*ε))≤1/2 := by
    have hh := mul_le_mul_of_nonneg_left (min_le_right (1/48:ℝ) (12*K*L)⁻¹)
      (show 0≤6*K*L by positivity)
    have hEq : (6*K*L)*(12*K*L)⁻¹=1/2 := by
      field_simp [hK.ne',hL.ne'] <;> norm_num
    rw [hEq] at hh
    linarith only [show K*(6*(L*ε))=(6*K*L)*ε by ring,hh]
  obtain ⟨hU,hRD,hCD⟩ := isUnit_det_matrixPerturbed_and_inverse_sums_le D₀ D hD₀ hK.le
    (show 0≤6*(L*ε) by positivity) hT hRow hCol
    (fun i ↦ (hSum.1 i).trans (mul_le_mul_of_nonneg_left hD (by norm_num)))
    (fun j ↦ (hSum.2 j).trans (mul_le_mul_of_nonneg_left hD (by norm_num)))
  have hK₂ : 0≤2*K := by positivity
  exact ⟨hU,(l2_norm_le_ginibreComplexSchurTest _ hK₂ hK₂ hRD hCD).trans_eq
    (by rw [← sq,Real.sqrt_sq hK₂]),hRD,hCD⟩

end NHBandPoisson
