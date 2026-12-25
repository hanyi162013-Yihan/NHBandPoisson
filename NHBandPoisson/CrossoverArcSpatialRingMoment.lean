module

public import NHBandPoisson.CrossoverArcCompanionDualDensity
public import NHBandPoisson.CrossoverArcSpatialRingFactorization
public import NHBandPoisson.CrossoverArcSpatialRedistribution
public import NHBandPoisson.CrossoverRankOneSchurBlockMark

/-! The spatial dual border moment has a finite ring integral with
site-dependent ordinary spectral sources and an amplitude border. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal ComplexOrder

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "J" => Fin (l+1)
local notation "I" => J × Fin 1
local notation "P" => Fin l
local notation "K" => Fin 1
local notation "U" => ComplexUnitary R

def crossoverArcWeightedPinColumn (d : (Fin 1⊕Fin m)≃Site (1+k) (l+1))
    (g : J→ℂ) (u : U) : R→ℂ :=
  fun i ↦ g (d i).1*u.val i (Sum.inl 0)

theorem sum_norm_sq_crossoverArcWeightedPinColumn
    (d : (Fin 1⊕Fin m)≃Site (1+k) (l+1)) (g : J→ℂ) (u : U) :
    (∑ i : R,‖crossoverArcWeightedPinColumn d g u i‖^2)=
      ∑ i : J,‖g i‖^2*crossoverRankOneSchurBlockMass d u i := by
  let F (i : R) := ‖crossoverArcWeightedPinColumn d g u i‖^2
  change (∑ i : R,F i)=_
  rw [← d.symm.sum_comp F,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [F,crossoverArcWeightedPinColumn,d.apply_symm_apply,norm_mul,mul_pow,← Finset.mul_sum]
  rw [crossoverRankOneSchurBlockMass_eq_blockMass]
  rfl

set_option maxHeartbeats 5400000 in
theorem exists_crossoverArcSpatialBorderSquaredMoment_eq_ringIntegral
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
      crossoverArcSpatialBorderSquaredMoment d q (6*W)⁻¹ (fun i ↦ a (d i).1) (fun i ↦ z (d i).1)
        u (crossoverArcWeightedPinColumn d g u)=
      ENNReal.ofReal ((∑ i : J,‖g i‖^2*crossoverRankOneSchurBlockMass d u i)*
        (∫ X : J→Matrix K K ℂ,∫ Y : J→ComplexUnitary K,
          ginibreFormalSpatialFactoredDeterminant (RingHom.id ℂ) D (fun _ ↦ 0) (fun i _ ↦ z i)
            E C ginibreRingOrdinaryWeight k (fun i ↦ X i*(Y i).val)
            (fun i ↦ (Y i).valᴴ) ∂μ ∂ν).re) := by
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
  rw [crossoverArcSpatialBorderSquaredMoment_eq_duality d q _ _ u r hu]
  unfold crossoverArcSpatialDualBorderMoment
  change ENNReal.ofReal (c^2*(∫ ξ : J × (K × K)→ℂ,(_:ℂ)
    ∂Measure.pi (fun _ : J × (K × K) ↦ circularGaussian (2*W)⁻¹)).re)=_
  rw [hc]
  have hD := crossoverRankOneSpatialDualMean_eq_projected d q a z u v hu
  dsimp only at hD
  rw [hD]
  have hW : 0<W := by dsimp only [W]; positivity
  have hRedis := integral_ginibreSpatialFactoredGaussian_eq_redistributed (k:=1) W hW D
    (fun _ : K ↦ 0) (fun (i : J) (_ : K) ↦ z i) E C ginibreRingOrdinaryWeight k
  dsimp only at hRedis
  rw [← hRedis]
  refine congrArg (fun s : ℂ ↦ ENNReal.ofReal (rho*s.re)) ?_
  exact integral_congr_ae (Filter.Eventually.of_forall (hF a z))

end NHBandPoisson
