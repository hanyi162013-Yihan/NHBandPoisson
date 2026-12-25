module

public import NHBandPoisson.CrossoverArcPhysicalWindingIntegral

/-! Positivity of the signed winding integral at a Schur pin. The raw
complex duality identity identifies the untruncated real part with a
Gaussian expectation of a squared border determinant. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate ComplexOrder

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin 1
local notation "K" => Fin 1
local notation "M" => Matrix F F ℂ
local notation "P" => Fin l
local notation "I" => J × Fin 1

section
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R
set_option maxHeartbeats 5400000 in
theorem exists_crossoverArcSpatialRingIntegral_nonneg
    (d : (Fin 1⊕Fin m)≃Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    (g : J→ℂ) (u : U) (hg : ∃ i,g i≠0)
    (hMass : ∀ i,(schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef)
    (hu : ∀ i,(schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) i).det≠0) :
    ∃ Q Q₀ : Matrix I K ℂ, ∃ L H : Matrix I P ℂ, ∃ B : J→Matrix K K ℂ,
      (Real.sqrt (∑ i : J,‖g i‖^2*crossoverRankOneSchurBlockMass d u i):ℂ) • Q₀=
        Matrix.diagonal (fun i : I ↦ g i.1)*Q ∧
      (Matrix.fromCols Q₀ L)ᴴ*Matrix.fromCols Q₀ L=1 ∧
      (Matrix.fromCols Q H)ᴴ*Matrix.fromCols Q H=1 ∧
      (∀ i,(B i).PosDef ∧ B i*B i=schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
        ∀ a b,Q (i,a) b=B i a b) ∧
      ∀ (a z : J→ℂ),
      let W := ((1+k:ℕ):ℝ≥0)
      let E (i : J) := Lᴴ*ginibreRingAmplitudeBlock i*L
      let C (i : J) := flagComplementCovariance (ginibreRingAmplitudeActive i) Q H
      let D := ginibreSpatialProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive
        Q L H (fun i ↦ crossoverRankOneScalarMatrix (a i)) (Matrix.diagonal (fun i : I ↦ z i.1))
      let ν := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W 1 1)
      let μ := Measure.pi (fun _ : J ↦ complexUnitaryHaar K)
      0 ≤ (∑ i : J,‖g i‖^2*crossoverRankOneSchurBlockMass d u i)*
        (∫ X : J→Matrix K K ℂ,∫ Y : J→ComplexUnitary K,
          ginibreFormalSpatialFactoredDeterminant (RingHom.id ℂ) D (fun _ ↦ 0) (fun i _ ↦ z i)
            E C ginibreRingOrdinaryWeight k (fun i ↦ X i*(Y i).val)
            (fun i ↦ (Y i).valᴴ) ∂μ ∂ν).re := by
  let r := crossoverArcWeightedPinColumn d g u
  let v := crossoverArcOutputFrame r
  let rho := ∑ i : J,‖g i‖^2*crossoverRankOneSchurBlockMass d u i
  let c := Real.sqrt (∑ i : R,‖r i‖^2)
  have hs (i : J) : 0<crossoverRankOneSchurBlockMass d u i :=
    crossoverRankOneSchurBlockMass_pos d u hMass i
  have hρ : 0<rho := by
    obtain ⟨i,hi⟩ := hg
    exact (mul_pos (sq_pos_of_pos ((norm_pos_iff).mpr hi)) (hs i)).trans_le
      (Finset.single_le_sum (f:=fun j : J ↦ ‖g j‖^2*crossoverRankOneSchurBlockMass d u j)
        (fun j _ ↦ mul_nonneg (sq_nonneg _) (hs j).le) (Finset.mem_univ i))
  have hc : c^2=rho := by
    unfold c
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)),sum_norm_sq_crossoverArcWeightedPinColumn]
  have hc₀ : (c:ℂ)≠0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact fun h ↦ hρ.ne' (by simpa only [h,zero_pow (by decide : (2:ℕ)≠0)] using hc.symm)
  have hV : (c:ℂ) • schurFlagUnitaryColumns v=
      Matrix.diagonal (fun i : R ↦ g (d i).1)*schurFlagUnitaryColumns u := by
    ext i j
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    rw [Matrix.smul_apply,Matrix.diagonal_mul]
    exact (congrFun (crossoverArcOutputFrame_scaled_column r) i).symm
  obtain ⟨Q,Q₀,L,H,B,hWeighted,hL,hH,hB,hF⟩ := exists_det_ginibreSpatialRingDuality_eq_factors d u v g hc₀ hV hMass
  have hc' : c=Real.sqrt rho := by unfold c; rw [sum_norm_sq_crossoverArcWeightedPinColumn]
  rw [hc'] at hWeighted
  refine ⟨Q,Q₀,L,H,B,hWeighted,hL,hH,hB,?_⟩
  intro a z W E C D ν μ
  have hDual := integral_crossoverRankOneSpatialBorder_sq_eq_mixedDuality d q
    (fun i ↦ a (d i).1) (fun i ↦ z (d i).1) u v (c:ℂ) hu
  dsimp only at hDual
  have hNonneg := congrArg Complex.re hDual
  let ν₀ := schurFlagRegressionSampleLaw (schurFlagReindexedRingSupport d) q (6 * W)⁻¹
  let V x := ‖crossoverRankOneSpatialBorder d q (fun i ↦ a (d i).1) (fun i ↦ z (d i).1) u
    ((c:ℂ) • v.val.col (Sum.inl 0)) x‖^2
  have hR : (∫ x, (V x : ℂ) ∂ν₀) = ((∫ x, V x ∂ν₀ : ℝ) : ℂ) := integral_ofReal
  change (∫ x, (V x : ℂ) ∂ν₀).re = _ at hNonneg
  rw [hR,Complex.ofReal_re,Complex.re_ofReal_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),hc] at hNonneg
  have hPos := (integral_nonneg (fun _ ↦ sq_nonneg _)).trans_eq hNonneg
  have hD := crossoverRankOneSpatialDualMean_eq_projected d q a z u v hu
  dsimp only at hD
  rw [hD] at hPos
  have hW : 0<W := by dsimp only [W]; positivity
  have hRedis := integral_ginibreSpatialFactoredGaussian_eq_redistributed (k:=1) W hW D
    (fun _ : K ↦ 0) (fun (i : J) (_ : K) ↦ z i) E C ginibreRingOrdinaryWeight k
  dsimp only at hRedis
  rw [← hRedis]
  have hEq := integral_congr_ae (μ := Measure.pi (fun _ : J × (K × K) ↦ circularGaussian (2*W)⁻¹))
    (Filter.Eventually.of_forall (hF a z))
  rw [← hEq]
  exact hPos

end

set_option synthInstance.maxSize 256 in
set_option maxHeartbeats 5100000 in
theorem crossoverArcPhysicalSignedWindingMoment_schur_nonneg (hSize : 3≤l+1)
    (d : (Fin 1⊕Fin m)≃Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    (g a : J→ℂ) (w : ℂ) (u : ComplexUnitary (Fin 1⊕Fin m)) (hg : ∃ i,g i≠0)
    (hMass : ∀ i,(schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef)
    (hu : ∀ i,(schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) i).det≠0) :
    0 ≤ (crossoverArcPhysicalSignedWindingMoment k (crossoverRankOneSchurLogIncrements d u) a g w).re := by
  let W := ((1+k:ℕ):ℝ≥0)
  let ν := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W 1 1)
  let μ := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
  let b := crossoverRankOneSchurLogIncrements d u
  let z (i : J) := a i+w*g i
  obtain ⟨Q,Q₀,L,U,B,hW,hL,hU,hB,hMom⟩ :=
    exists_crossoverArcSpatialRingIntegral_nonneg d q g u hg hMass hu
  have hQ := crossoverRankOneSchurAmplitude_eq_heights d u hMass Q B hB
  rw [hQ] at hW hU hMom
  let ρ := ∑ i : J,‖g i‖^2*crossoverRankOneSchurBlockMass d u i
  have hρ : 0≤ρ := Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _)
    (crossoverRankOneSchurBlockMass_pos d u hMass i).le
  let Q' := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (crossoverRankOneSchurHeights b)
  let E (i : J) := Lᴴ*ginibreRingAmplitudeBlock i*L
  let C (i : J) := flagComplementCovariance (ginibreRingAmplitudeActive i) Q' U
  let D := ginibreSpatialProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive
    Q' L U (fun i ↦ crossoverRankOneScalarMatrix (a i)) (Matrix.diagonal (fun i : I ↦ z i.1))
  let F₀ (R : J→M) (Y : J→ComplexUnitary F) := ginibreFormalSpatialFactoredDeterminant (RingHom.id ℂ)
    D (fun _ : F ↦ 0) (fun i _ ↦ z i) E C ginibreRingOrdinaryWeight k
    (fun i ↦ R i*(Y i).val) (fun i ↦ (Y i).valᴴ)
  have hF (R : J→M) (Y : J→ComplexUnitary F) :
      (ρ:ℂ)*F₀ R Y=crossoverArcPhysicalCompanionFactor b a g w R Y k := by
    have h := det_ginibreFormalSpatialRankOneSpecial_eq_modeBorder hSize b Q₀ L U a g w
      (Real.sqrt ρ:ℂ) R Y hL hU hW
    dsimp only at h
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hρ] at h
    unfold F₀ ginibreFormalSpatialFactoredDeterminant crossoverArcPhysicalCompanionFactor
    rw [← mul_assoc]
    congr 1
  have hPos : 0 ≤ ρ*(∫ R,∫ Y,F₀ R Y ∂μ ∂ν).re := hMom a z
  rw [← integral_crossoverArcPhysicalCompanionFactor_eq_signedWindingMoment hSize d q g a w u hg hMass hu]
  change 0 ≤ (∫ R,∫ Y,crossoverArcPhysicalCompanionFactor b a g w R Y k ∂μ ∂ν).re
  simp_rw [← hF, integral_const_mul]
  rwa [Complex.re_ofReal_mul]

end NHBandPoisson
