module

public import NHBandPoisson.GinibreRankOneMarkedIntensity
public import NHBandPoisson.RingGinibreOnePointBounds

/-! The rank-one unfolding and the Palm block-mass readout use the
same coarea normalization. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

set_option maxHeartbeats 5200000 in
theorem crossoverRankOneSpectralDensity_eq_ringGinibreOnePoint (l n : ℕ) (a : ℂ) :
    crossoverRankOneSpectralDensity l n a=((1+n)*(l+1):ℕ)*
      ringGinibreSchurDensity (1+n) (l+1) 1 a 0 := by
  let W := 1+n
  let L := l+1
  let d := crossoverRankOneRingLayout l n
  let p := schurFlagRingPivots d (by omega : 1≤1+n)
  have hW : 0<W := by unfold W; omega
  have hL : 0<L := l.succ_pos
  have hp : 1≤W := Nat.succ_le_of_lt hW
  have hSize : 1+(crossoverRankOneRingSize l n-1)=L*W := by
    rw [Nat.add_comm, Nat.sub_add_cancel (Nat.succ_le_of_lt (crossoverRankOneRingSize_pos l n))]
    rfl
  have hPhys := schurFlagHaarPhysicalDensity_eq_finiteFlagFormula d p hW hSize (fun _ ↦ a)
  have hV : ‖(Matrix.vandermonde (fun _ : Fin 1 ↦ a)).det‖^2=1 := by simp [Matrix.vandermonde]
  rw [hV,ENNReal.ofReal_one,one_mul] at hPhys
  have hDen : crossoverRankOneSpectralDensity l n a=
      (schurFlagFiniteDividedDensity d p (fun _ ↦ a)).toReal := congrArg ENNReal.toReal hPhys
  rw [hDen]
  unfold ringGinibreSchurDensity ringGinibreSchurDividedDensity
  rw [dite_eq_left ⟨hW,hL,hp⟩]
  have hSq : squaredVandermonde (0:Fin 1→ℂ)=1 := by simp [squaredVandermonde,Matrix.vandermonde]
  simp only [hSq,one_mul,Pi.zero_apply,smul_zero,add_zero]
  change _=((W*L:ℕ):ℝ)*((ginibreUnfoldingScale W L)⁻¹^2*
    (schurFlagFiniteDividedDensity d p (fun _ ↦ a)).toReal)
  rw [ginibreUnfoldingScale,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _),← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hW.ne' hL.ne')),one_mul]

def ginibreRankOneLatticeMassDeviation (l : ℕ) (p : C(unitInterval,ℝ)) : ℝ :=
  ‖fun i : Fin (l+1) ↦ p (quadraticRingSiteTime i)-1‖

theorem measurable_ginibreRankOneLatticeMassDeviation (l : ℕ) :
    Measurable (ginibreRankOneLatticeMassDeviation l) := by
  apply Measurable.norm
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have hEval : Continuous (fun p : C(unitInterval,ℝ) ↦ p (quadraticRingSiteTime i)) := by fun_prop
  exact hEval.measurable.sub_const 1

theorem ae_ginibreRankOneLatticeMassDeviation_readout {l n s : ℕ}
    (d : (Fin 1⊕Fin s)≃Site (1+n) (l+1)) :
    ∀ᵐ u ∂complexUnitaryHaar (Fin 1⊕Fin s),
      ginibreRankOneLatticeMassDeviation l (crossoverRankOneLatticeProfileOfMasses
        (crossoverRankOneSchurBlockMass d u))=ginibreRankOneBlockMassDev d u := by
  filter_upwards [ae_schurFlagRingBlockMass_posDef d (by omega : 0<1+n) (by omega : 1≤1+n)] with u hu
  unfold ginibreRankOneLatticeMassDeviation ginibreRankOneBlockMassDev
  congr 1
  funext i
  rw [crossoverRankOneLatticeProfileOfMasses_at_site _ (crossoverRankOneSchurBlockMass_pos d u hu)
    (sum_crossoverRankOneSchurBlockMass d u)]
  simp only [Nat.cast_succ,crossoverRankOneSchurBlockMass]

set_option maxHeartbeats 6100000 in
theorem ginibreRankOneHaarMassMoment_eq_profile_lintegral {l n s : ℕ}
    (d : (Fin 1⊕Fin s)≃Site (1+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    (a : ℂ) (m : ℕ) :
    let N := (1+n)*(l+1)
    let c := ENNReal.ofReal (schurFlagReferenceVolumeFactor N 1)
    let mark (A : Fin (l+1)→Matrix (Fin 1) (Fin 1) ℂ) := (((ginibreRankOneGramMassDeviation A)^m:ℝ):ℂ)
    let μ := crossoverRankOneHaarLatticeProfileMeasure d p a
    ginibreSchurHaarMarkedValue d p (fun _ ↦ a) mark=
      ((c*(∫⁻ x,ENNReal.ofReal ((ginibreRankOneLatticeMassDeviation l x)^m) ∂μ)).toReal:ℂ) := by
  intro N c mark μ
  let f (A : Fin (l+1)→Matrix (Fin 1) (Fin 1) ℂ) := (ginibreRankOneGramMassDeviation A)^m
  let F (p : C(unitInterval,ℝ)) := ENNReal.ofReal ((ginibreRankOneLatticeMassDeviation l p)^m)
  have hf : Measurable f := measurable_ginibreRankOneGramMassDeviation.pow_const m
  have hF : Measurable F := ((measurable_ginibreRankOneLatticeMassDeviation l).pow_const m).ennreal_ofReal
  have h := ginibreRankOneHaarMarkedValue_eq_lintegral d p a f hf (fun _ ↦ pow_nonneg (norm_nonneg _) _)
  dsimp only at h
  rw [show ginibreSchurHaarMarkedValue d p (fun _ ↦ a) mark=_ from h]
  change ((c*(∫⁻ u,crossoverRankOneHaarProfileWeight d p a u*ENNReal.ofReal
    (f (schurFlagRingBlockMass d (schurFlagUnitaryColumns u))) ∂complexUnitaryHaar _)).toReal:ℂ)=
    ((c*(∫⁻ x,F x ∂μ)).toReal:ℂ)
  rw [show (∫⁻ x,F x ∂μ)=_ from lintegral_crossoverRankOneHaarLatticeProfileMeasure d p a hF]
  congr 3
  apply lintegral_congr_ae
  filter_upwards [ae_ginibreRankOneLatticeMassDeviation_readout d] with u hu
  unfold F f
  rw [hu,ginibreRankOneBlockMassDev_eq_gram]

end NHBandPoisson
