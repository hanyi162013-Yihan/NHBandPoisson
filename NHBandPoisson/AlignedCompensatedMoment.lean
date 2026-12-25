module

public import NHBandPoisson.PositiveMaskedMoment
public import NHBandPoisson.AlignedAmplitudeForm
public import NHBandPoisson.SpectralVariancePerturbation

/-! After spreading the amplitude mean, one may subtract the spectral
variance required for the inverse-overlap bound. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder ComplexConjugate

namespace NHBandPoisson

variable {W ℓ : ℕ}

def survivingAmplitudeEmbedding (a : Fin W) {s : Finset (Site W ℓ)}
    (hs : s∈transverseDiagonalSubsets a) : Fin ℓ ↪ {i : Site W ℓ // i∉s} where
  toFun j := (survivingAmplitudeEquiv a hs j).val
  inj' := fun _ _ he ↦ congrArg (fun i : {i : Site W ℓ // i∉s} ↦ i.val.1) he

theorem map_survivingAmplitudeEmbedding (a : Fin W) {s : Finset (Site W ℓ)}
    (hs : s∈transverseDiagonalSubsets a) :
    Finset.univ.map (survivingAmplitudeEmbedding a hs)=survivingAmplitudeColumns a s := by
  apply Finset.ext
  intro i
  constructor
  · intro hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact (survivingAmplitudeEquiv a hs j).property
  · intro hi
    let j := (survivingAmplitudeEquiv a hs).symm ⟨i,hi⟩
    exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,
      congrArg Subtype.val ((survivingAmplitudeEquiv a hs).apply_symm_apply ⟨i,hi⟩)⟩

private theorem spreadAlignedMoments_mixed_zero (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (hμ : ∀ k, 0<μ k) (hb : μ b=1) (s : Finset (Site W ℓ))
    (r x y : {i : Site W ℓ // i∉s}) (hxy : ¬(x.val.2=a ↔ y.val.2=a)) :
    spreadAlignedMoments b a z μ s r x y=0 := by
  have hCov : centeredAlignedRowMoment b a z μ r.val x.val y.val=0 := by
    have hne : x.val≠y.val := fun he ↦ hxy (he ▸ Iff.rfl)
    rw [centeredAlignedRowMoment_projection b a z μ hμ hb]
    by_cases hx : x.val.2=a
    · have hy : y.val.2≠a := fun h ↦ hxy (iff_of_true hx h)
      simp [alignedVector,hy,hne]
    · simp [alignedVector,hx,hne]
  have hMean (p : Site W ℓ) (hp : p.2≠a) : scaledAlignedMean b a z μ (r.val.1,a) p=0 := by
    have h : (r.val.1,a)≠p := fun e ↦ hp (congrArg Prod.snd e.symm)
    simp [scaledAlignedMean,jacobianRowMean_aligned_transverse b a z μ hb (r.val.1,a) p hp,h]
  dsimp only [spreadAlignedMoments,Matrix.add_apply,Matrix.submatrix_apply,Matrix.smul_apply,
    Matrix.vecMulVec_apply]
  rw [hCov,zero_add]
  by_cases hx : x.val.2=a
  · have hy : y.val.2≠a := fun h ↦ hxy (iff_of_true hx h)
    rw [hMean _ hy,map_zero,mul_zero,smul_zero]
  · rw [hMean _ hx,zero_mul,smul_zero]

set_option maxHeartbeats 800000 in
theorem spreadAlignedMoments_sub_spectralQuarter_posSemidef (b : Fin ℓ) (a : Fin W)
    (z : ℂ) (hz : ‖z‖≤1) (μ : Fin ℓ → ℝ) (hμ : ∀ k, 0<μ k) (hb : μ b=1)
    {s : Finset (Site W ℓ)} (hs : s∈transverseDiagonalSubsets a) (r : {i : Site W ℓ // i∉s}) :
    (spreadAlignedMoments b a z μ s r-coordinateMoment (survivingAmplitudeEmbedding a hs b)
      ((μ r.val.1/(4*(W:ℝ)):ℝ):ℂ)).PosSemidef := by
  let I := {i : Site W ℓ // i∉s}
  let e := survivingAmplitudeEmbedding a hs
  let cols := survivingAmplitudeColumns a s
  let M := spreadAlignedMoments b a z μ s r
  let k := r.val.1
  let S := alignedAmplitudeScale a μ k
  let p := alignedRowShare a μ (k,a)
  let γ : ℝ := μ k/(4*(W:ℝ))
  let δ : ℝ := (3/4)*p k
  let B := M-coordinateMoment (e b) (γ:ℂ)
  have hS : 0<S := alignedAmplitudeScale_pos a μ hμ k
  have hγ : S*δ=γ := by
    have hWs : (W:ℝ)≠0 := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt).ne'
    have hMass := (alignedRowMass_pos a μ hμ (k,a)).ne'
    unfold S δ p γ
    rw [alignedAmplitudeScale,entryVariance_eq_inv_three_width,alignedRowShare_self]
    field_simp
  have hN : (normalizedAlignedAmplitudeMoment b a z μ s k-coordinateMoment b (δ:ℂ)).PosSemidef := by
    apply amplitudeSiteMoment_sub_spectral_posSemidef b k p (alignedRowShare_nonneg a μ hμ _)
      (sum_alignedRowShare a μ hμ _) (three_le_alignedAmplitudeMultiplier a hs k) _ le_rfl z hz
    exact mul_nonneg (by norm_num) (alignedRowShare_nonneg a μ hμ _ _)
  have hE : B.submatrix e e=S • (normalizedAlignedAmplitudeMoment b a z μ s k-coordinateMoment b (δ:ℂ)) := by
    have hM : M.submatrix e e=S • normalizedAlignedAmplitudeMoment b a z μ s k :=
      spreadAlignedMoments_amplitudeSubmatrix b a z μ hμ hb hs r
    have hc : (coordinateMoment (e b) (γ:ℂ)).submatrix e e=S • coordinateMoment b (δ:ℂ) := by
      apply Matrix.ext
      intro j l
      have hC : (S:ℂ)*(δ:ℂ)=(γ:ℂ) := by exact_mod_cast hγ
      by_cases hj : j=b <;> by_cases hl : l=b <;>
        simp [coordinateMoment,e.injective.eq_iff,hj,hl,Complex.real_smul,hC]
    rw [show B=M-coordinateMoment (e b) (γ:ℂ) from rfl,Matrix.submatrix_sub]
    change M.submatrix e e-(coordinateMoment (e b) (γ:ℂ)).submatrix e e=_
    rw [hM,hc,smul_sub]
  have hAmplitude : (maskMoment cols B).PosSemidef := by
    have h := posSemidef_maskMoment_of_submatrix e B (hE.symm ▸ hN.smul hS.le)
    simpa only [e,cols,map_survivingAmplitudeEmbedding] using h
  have hTransverse : (maskMoment colsᶜ M).PosSemidef :=
    maskMoment_posSemidef _ (spreadAlignedMoments_posSemidef b a z μ s r)
  have hEq : B=maskMoment cols B+maskMoment colsᶜ M := by
    apply Matrix.ext
    intro x y
    have hx (h : x=e b) : x.val.2=a := by rw [h]; rfl
    have hy (h : y=e b) : y.val.2=a := by rw [h]; rfl
    by_cases hx' : x.val.2=a <;> by_cases hy' : y.val.2=a
    · simp [maskMoment,cols,survivingAmplitudeColumns,hx',hy']
    · have hMixed := spreadAlignedMoments_mixed_zero b a z μ hμ hb s r x y
        (fun h ↦ hy' (h.mp hx'))
      simp [B,M,coordinateMoment,maskMoment,cols,survivingAmplitudeColumns,hx',hy',mt hy hy',hMixed]
    · have hMixed := spreadAlignedMoments_mixed_zero b a z μ hμ hb s r x y
        (fun h ↦ hx' (h.mpr hy'))
      simp [B,M,coordinateMoment,maskMoment,cols,survivingAmplitudeColumns,hx',hy',mt hx hx',hMixed]
    · simp [B,coordinateMoment,maskMoment,cols,survivingAmplitudeColumns,hx',hy',mt hx hx']
  change B.PosSemidef
  rw [hEq]
  exact hAmplitude.add hTransverse

end NHBandPoisson
