module

public import NHBandPoisson.CrossoverArcCanonicalSourceBound
public import NHBandPoisson.CrossoverRankOneCanonicalGrade

/-! The spatial source minors retain the disjoint-interval staircase
bound after multiplication by the local row-normalized pin kernel. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

set_option maxHeartbeats 2600000 in
theorem norm_det_submatrix_mul_le_of_rowSums {I J K U : Type*}
    [Fintype J] [Fintype U] [DecidableEq U]
    (A : Matrix I J ℂ) (B : Matrix J K ℂ) (r : U→I) (c : U→K)
    {a M : ℝ} (hM : 0≤M)
    (hA : ∀ i, (∑ j,‖A i j‖)≤a) (hB : ∀ f : U→J, ‖(B.submatrix f c).det‖≤M) :
    ‖((A*B).submatrix r c).det‖≤a^(Fintype.card U)*M := by
  classical
  let P := A.submatrix r id
  let Q := B.submatrix id c
  let D : (U→ℂ) [⋀^U]→ₗ[ℂ] ℂ := Matrix.detRowAlternating
  have hPQ : P*Q=fun i ↦ ∑ j,P i j • Q j := by
    ext i j
    simp [Matrix.mul_apply,smul_eq_mul]
  have h : (P*Q).det=∑ f : U→J,(∏ i,P i (f i))*(B.submatrix f c).det := by
    rw [hPQ]
    change D.toMultilinearMap (fun i ↦ ∑ j,P i j • Q j)=_
    rw [MultilinearMap.map_sum]
    apply Finset.sum_congr rfl
    intro f _
    exact D.map_smul_univ (fun i ↦ P i (f i)) (B.submatrix f c)
  change ‖(P*Q).det‖≤_
  rw [h]
  refine (norm_sum_le _ _).trans ?_
  calc
    _≤∑ f : U→J,(∏ i,‖A (r i) (f i)‖)*M := by
      apply Finset.sum_le_sum
      intro f _
      rw [norm_mul,norm_prod]
      exact mul_le_mul_of_nonneg_left (hB f) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    _=(∏ i : U, ∑ j : J,‖A (r i) j‖)*M := by
      rw [← Finset.sum_mul]
      exact congrArg (·*M) (Fintype.prod_sum (fun i j ↦ ‖A (r i) j‖)).symm
    _≤_ := by
      apply mul_le_mul_of_nonneg_right _ hM
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (fun i _ ↦ hA (r i))).trans_eq (by simp)

variable {l : ℕ}
local notation "J" => Fin (l+1)

theorem sum_norm_crossoverArcAmplitudeMeanKernel_row_le
    (hl : 3≤l+1) (h : J→ℂ) (h₀ : ∀ i,h i≠0) (i : J) :
    (∑ j,‖crossoverArcAmplitudeMeanKernel h i j‖)≤3 := by
  have hK (j : J) : ‖crossoverArcAmplitudeMeanKernel h i j‖≤1 := by
    have h := (Finset.single_le_sum (f:=fun s : J ↦ ‖crossoverArcAmplitudeMeanKernel h i s‖^2)
      (fun s _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans (sum_sq_norm_crossoverArcAmplitudeMeanKernel_row_le h h₀ i)
    apply le_of_sq_le_sq _ zero_le_one
    simpa only [one_pow] using h
  calc
    _≤∑ j : J,if Adjacent i j then (1:ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hJ : Adjacent i j
      · simpa only [hJ,ite_true] using hK j
      · simp [crossoverArcAmplitudeMeanKernel,hJ]
    _=3 := by rw [sum_if_adjacent_eq_neighbors hl]; simp

theorem sum_norm_crossoverArcSpatialMix_row_le (hl : 3≤l+1)
    (a s h : J→ℂ) (hh : ∀ i,h i≠0) {B C : ℝ} (ha : ∀ i,‖a i‖≤B) (hs : ∀ i,‖s i‖≤C)
    (i : J) :
    (∑ j,‖(Matrix.diagonal s+Matrix.diagonal a*(1-crossoverArcAmplitudeMeanKernel h)) i j‖)≤C+4*B := by
  let K := crossoverArcAmplitudeMeanKernel h
  let E (j : J) := (1:Matrix J J ℂ) i j
  have hK : (∑ j,‖K i j‖)≤3 := sum_norm_crossoverArcAmplitudeMeanKernel_row_le hl h hh i
  have hS : (∑ j,‖Matrix.diagonal s i j‖)=‖s i‖ := by
    simp only [Matrix.diagonal_apply,apply_ite,norm_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have hE : (∑ j,‖E j‖)=1 := by
    simp only [E,Matrix.one_apply,apply_ite,norm_zero,norm_one,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  calc
    _≤(∑ j : J,(‖Matrix.diagonal s i j‖+‖a i‖*(‖E j‖+‖K i j‖))) := by
      apply Finset.sum_le_sum
      intro j _
      rw [Matrix.add_apply,Matrix.diagonal_mul,Matrix.sub_apply]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))
    _=‖s i‖+‖a i‖*(1+∑ j,‖K i j‖) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,hS,hE]
    _≤C+4*B := by
      have hB : 0≤B := (norm_nonneg _).trans (ha i)
      linarith only [hs i,(mul_le_mul (ha i) (add_le_add_right hK 1) (by positivity) hB)]

set_option maxHeartbeats 3700000 in
theorem norm_det_submatrix_crossoverArcActualCanonicalSource_le
    {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ} (hI : Fintype.card I≤p)
    (hl : 3≤l+1) (x : Fin l→ℝ) (a s : J→ℂ) {B C : ℝ}
    (ha : ∀ i,‖a i‖≤B) (hs : ∀ i,‖s i‖≤C) (r c : I→J) :
    let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ i,x i)
    ‖((crossoverArcActualCanonicalSource b a s).submatrix r c).det‖≤
      (C+4*B)^(Fintype.card I)*Real.exp ((1/2)*ginibreScalarDiagonalIntervalSupport p x) := by
  intro b
  let h (i : J) := ginibreRingFrameNormalScale l*(Real.sqrt (crossoverRankOnePhysicalMass b i):ℂ)
  let e := crossoverRankOneModeSiteEquiv l
  let A := Matrix.diagonal s+Matrix.diagonal a*(1-crossoverArcAmplitudeMeanKernel h)
  have hh (i : J) : h i≠0 := by
    unfold h
    rw [← crossoverArcSchurAmplitude_apply b i]
    exact crossoverArcSchurAmplitude_ne_zero b i
  have hEq : crossoverArcActualCanonicalSource b a s=A*crossoverArcAmplitudeStaircase h :=
    crossoverArcActualCanonicalSource_eq_site_mul b a s
  have hArc : crossoverRankOneModeStaircase b=(crossoverArcAmplitudeStaircase h).submatrix e e := by
    have h := crossoverRankOneModeStaircase_eq_arcAmplitudeStaircase b
    dsimp only at h
    rw [show (fun i : J ↦ (ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights
      (crossoverRankOneSchurHeights b)) (i,0) 0)=_ from funext (crossoverArcSchurAmplitude_apply b)] at h
    exact h
  have hCut : crossoverArcAmplitudeStaircase h = crossoverRankOneCutStaircase x 1 := by
    have hC := smul_crossoverRankOneModeStaircase_eq_cut x 1
    dsimp only at hC
    rw [one_smul,show Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ i,x i)=b from rfl,hArc] at hC
    have H := congrArg (fun M ↦ Matrix.submatrix M e.symm e.symm) hC
    simpa only [e,Matrix.submatrix_submatrix,Equiv.self_comp_symm,Matrix.submatrix_id_id] using H
  rw [hEq,hCut]
  have hB : 0≤B := (norm_nonneg _).trans (ha 0)
  have hC : 0≤C := (norm_nonneg _).trans (hs 0)
  apply norm_det_submatrix_mul_le_of_rowSums A _ r c (Real.exp_nonneg _)
    (sum_norm_crossoverArcSpatialMix_row_le hl a s h hh ha hs)
  intro r
  simpa only [norm_one,one_pow,one_mul] using norm_det_submatrix_crossoverRankOneCutStaircase_le hI x 1 r c

theorem norm_det_submatrix_crossoverArcGaugedActualSource_le
    {I : Type*} [Fintype I] [DecidableEq I] (hl : 3≤l+1)
    (x : Fin l→ℝ) (y : J→ℝ) (a s : J→ℂ) {B C : ℝ}
    (ha : ∀ i,‖a i‖≤B) (hs : ∀ i,‖s i‖≤C) (r c : I→J⊕J) :
    let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ i,x i)
    ‖((crossoverArcGaugedSource y (crossoverArcActualCanonicalSource b a s)).submatrix r c).det‖≤
      (C+4*B)^(Fintype.card I)*Real.exp (ginibreScalarDiagonalIntervalSupport (Fintype.card I) x) := by
  intro b
  let Z := crossoverArcActualCanonicalSource b a s
  let u := crossoverRankOneAngularScalar y
  let L := Matrix.diagonal (Sum.elim (fun _ : J ↦ 1) u)
  let R := Matrix.diagonal (Sum.elim (star ∘ u) (fun _ : J ↦ 1))
  rw [← crossoverArcGaugedSource_eq_diagonal_action]
  change ‖((L*ginibreResidualOffDiagonal Z*R).submatrix r c).det‖≤_
  rw [norm_det_submatrix_diagonal_unit_gauge]
  · have hB : 0≤B := (norm_nonneg _).trans (ha 0)
    have hC : 0≤C := (norm_nonneg _).trans (hs 0)
    refine (norm_det_submatrix_ginibreResidualOffDiagonal_le_of_minors Z r c
      (by positivity : 0≤C+4*B) (Real.exp_nonneg _)
      (fun _ _ _ hCard r c ↦ norm_det_submatrix_crossoverArcActualCanonicalSource_le hCard hl x a s ha hs r c)).trans_eq ?_
    rw [pow_two,← Real.exp_add]
    ring_nf
  · rintro (i|i) <;> simp [u,norm_crossoverRankOneAngularScalar]
  · rintro (i|i) <;> simp [u,norm_crossoverRankOneAngularScalar]

end NHBandPoisson
