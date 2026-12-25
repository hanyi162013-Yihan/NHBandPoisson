module

public import NHBandPoisson.AlignedCompensatedMoment

/-! The compensated aligned determinant is nonnegative, yielding the
weighted cofactor bound needed for the inverse overlap. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder ComplexConjugate

namespace NHBandPoisson

variable {W ℓ : ℕ}

private theorem determinantMoment_spreadAlignedMoments_compensated (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (hμ : ∀ k, 0<μ k) (hb : μ b=1) (γ : Fin ℓ → ℝ)
    (s : Finset (Site W ℓ)) (hs : s∈transverseDiagonalSubsets a) :
    determinantMoment (fun r : {i : Site W ℓ // i∉s} ↦
      ((alignedAmplitudeMeanMoments b a z μ r.val)-coordinateMoment (b,a) (γ r.val.1:ℂ)).submatrix
        Subtype.val Subtype.val) =
      determinantMoment (fun r : {i : Site W ℓ // i∉s} ↦
        spreadAlignedMoments b a z μ s r-coordinateMoment (survivingAmplitudeEmbedding a hs b) (γ r.val.1:ℂ)) := by
  let I := {i : Site W ℓ // i∉s}
  let block (r : I) := r.val.1
  let center (k : Fin ℓ) : I := survivingAmplitudeEmbedding a hs k
  let e : I → Site W ℓ := Subtype.val
  let M (r : I) : Matrix I I ℂ := (centeredAlignedRowMoment b a z μ r.val).submatrix e e-
    coordinateMoment (center b) (γ (block r):ℂ)
  let v (k : Fin ℓ) (c : I) := scaledAlignedMean b a z μ (k,a) c.val
  have hM (i j : I) (hij : block i=block j) : M i=M j := by
    unfold M
    rw [centeredAlignedRowMoment_eq_of_block_eq b a z μ hμ hb hij,hij]
  have hSpread := determinantMoment_spread_blockMeans M block center (fun _ ↦ rfl) hM v
    (fun k c ↦ conj (v k c))
  have hCoord (d : ℂ) : (coordinateMoment (b,a) d).submatrix e e=coordinateMoment (center b) d := by
    apply Matrix.ext
    intro x y
    have hX (t : I) : e t=(b,a) ↔ t=center b := by
      change t.val=(center b).val ↔ _
      exact Subtype.coe_inj
    simp only [Matrix.submatrix_apply,coordinateMoment,Matrix.of_apply,hX]
  have hLeft (r : I) :
      ((alignedAmplitudeMeanMoments b a z μ r.val)-coordinateMoment (b,a) (γ r.val.1:ℂ)).submatrix e e=
        M r+(if r=center (block r) then Matrix.vecMulVec (v (block r))
          (fun c ↦ conj (v (block r) c)) else 0) := by
    rw [Matrix.submatrix_sub]
    change (alignedAmplitudeMeanMoments b a z μ r.val).submatrix e e-(coordinateMoment (b,a) (γ r.val.1:ℂ)).submatrix e e=_
    rw [hCoord]
    have hr : r=center (block r) ↔ r.val.2=a := by
      exact ⟨fun h ↦ congrArg (fun t : I ↦ t.val.2) h,fun h ↦ Subtype.ext (Prod.ext rfl h)⟩
    by_cases hA : r.val.2=a
    · have he : r.val=(block r,a) := Prod.ext rfl hA
      have hh := congrArg (scaledAlignedMean b a z μ) he
      apply Matrix.ext
      intro j k
      simp only [alignedAmplitudeMeanMoments,ite_eq_left hA,ite_eq_left (hr.mpr hA),
        Matrix.submatrix_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.vecMulVec_apply,M,e,v,hh,block]
      ring
    · simp only [alignedAmplitudeMeanMoments,ite_eq_right hA,ite_eq_right (mt hr.mp hA),add_zero,M]
      rfl
  have hRight (r : I) :
      M r+(((Finset.univ.filter (fun j : I ↦ block j=block r)).card:ℂ)⁻¹) •
        Matrix.vecMulVec (v (block r)) (fun c ↦ conj (v (block r) c))=
        spreadAlignedMoments b a z μ s r-coordinateMoment (center b) (γ (block r):ℂ) := by
    change (centeredAlignedRowMoment b a z μ r.val).submatrix e e-coordinateMoment (center b) (γ (block r):ℂ)+
      _=((centeredAlignedRowMoment b a z μ r.val).submatrix e e+_)-coordinateMoment (center b) (γ (block r):ℂ)
    abel
  change determinantMoment (fun r : I ↦ ((alignedAmplitudeMeanMoments b a z μ r.val)-
      coordinateMoment (b,a) (γ r.val.1:ℂ)).submatrix e e)=_
  simp_rw [hLeft]
  rw [hSpread]
  simp_rw [hRight]
  rfl

set_option maxHeartbeats 950000 in
theorem determinantMoment_aligned_compensated_nonneg (b : Fin ℓ) (a : Fin W)
    (z : ℂ) (hz : ‖z‖≤1) (μ : Fin ℓ → ℝ) (hμ : ∀ k, 0<μ k) (hb : μ b=1) :
    0≤(determinantMoment (fun r ↦ alignedScaledRowMoments b a z μ r-
      coordinateMoment (b,a) ((μ r.1/(4*(W:ℝ)):ℝ):ℂ))).re := by
  let γ (k : Fin ℓ) := μ k/(4*(W:ℝ))
  let d (r : Site W ℓ) : ℂ := if r.2=a then 0 else ((‖z‖^2:ℝ):ℂ)
  let A (r : Site W ℓ) := alignedAmplitudeMeanMoments b a z μ r-coordinateMoment (b,a) (γ r.1:ℂ)
  have he : (fun r ↦ alignedScaledRowMoments b a z μ r-coordinateMoment (b,a) (γ r.1:ℂ))=
      fun r ↦ A r+coordinateMoment r (d r) := by
    funext r
    rw [alignedScaledRowMoments_eq_amplitudeMean_add_diagonal b a z μ hb]
    unfold A d
    abel
  change 0≤(determinantMoment (fun r ↦ alignedScaledRowMoments b a z μ r-coordinateMoment (b,a) (γ r.1:ℂ))).re
  rw [he,determinantMoment_add_rows]
  simp_rw [determinantMoment_coordinate_subset]
  rw [← Finset.sum_subset (Finset.subset_univ (transverseDiagonalSubsets (ℓ := ℓ) a))]
  · simp only [Complex.re_sum]
    apply Finset.sum_nonneg
    intro s hs
    have hS : ∀ r∈s, r.2≠a := (Finset.mem_filter.mp hs).2
    have hD : (∏ r ∈ s, d r)=((‖z‖^2:ℝ):ℂ)^s.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun r hr ↦ ite_eq_right (hS r hr)
    rw [hD,← Complex.ofReal_pow,Complex.re_ofReal_mul]
    let I := {i : Site W ℓ // i∉s}
    let e : I → Site W ℓ := Subtype.val
    change 0≤(‖z‖^2)^s.card*(determinantMoment (fun r : I ↦
      ((alignedAmplitudeMeanMoments b a z μ r.val)-coordinateMoment (b,a) (γ r.val.1:ℂ)).submatrix e e)).re
    rw [determinantMoment_spreadAlignedMoments_compensated b a z μ hμ hb γ s hs]
    exact mul_nonneg (by positivity) (determinantMoment_nonneg _
      (fun r ↦ spreadAlignedMoments_sub_spectralQuarter_posSemidef b a z hz μ hμ hb hs r))
  · intro s _ hs
    have hn : ¬∀ r∈s, r.2≠a := by simpa [transverseDiagonalSubsets] using hs
    push Not at hn
    obtain ⟨r,hr,ha⟩ := hn
    have hD : d r=0 := ite_eq_left ha
    rw [Finset.prod_eq_zero hr hD,zero_mul]

theorem aligned_inverseOverlap_cofactorMoment_le (b : Fin ℓ) (a : Fin W)
    (z : ℂ) (hz : ‖z‖≤1) (μ : Fin ℓ → ℝ) (hμ : ∀ k, 0<μ k) (hb : μ b=1) :
    let M := alignedScaledRowMoments b a z μ
    (∑ r, (μ r.1/(W:ℝ))*(determinantMoment (spectralDeletionMoments M r (b,a))).re)≤
      4*(determinantMoment M).re := by
  let M := alignedScaledRowMoments b a z μ
  let γ (r : Site W ℓ) := μ r.1/(4*(W:ℝ))
  have h := weighted_spectralDeletion_le_of_nonneg_compensatedMoment M (b,a) γ
    (determinantMoment_aligned_compensated_nonneg b a z hz μ hμ hb)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num))
  rw [Finset.mul_sum]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro r _
  unfold γ
  ring

end NHBandPoisson
