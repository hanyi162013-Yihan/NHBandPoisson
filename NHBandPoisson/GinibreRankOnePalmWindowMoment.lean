module

public import NHBandPoisson.GinibreRankOnePalmBlockMassMoment

/-! The block-mass Palm bound controls the total marked moment
over all eigenvalues in a bulk window. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 5000000 in
theorem lintegral_crossoverRankOneHaarLatticeProfileMeasure_eq_Palm
    (l n : ℕ) (a : ℂ) (ha : 0<crossoverRankOneSpectralDensity l n a)
    (f : C(unitInterval,ℝ)→ℝ≥0∞) :
    let d := crossoverRankOneRingLayout l n
    let pv := schurFlagRingPivots d (by omega : 1≤1+n)
    let μ := crossoverRankOneHaarLatticeProfileMeasure d pv a
    let ν := crossoverRankOneHaarLatticePalmMeasure d pv a
    let c := ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+(crossoverRankOneRingSize l n-1)) 1)
    c*(∫⁻ x,f x ∂μ)=ENNReal.ofReal (crossoverRankOneSpectralDensity l n a)*(∫⁻ x,f x ∂ν) := by
  intro d pv μ ν c
  let Z := μ univ
  have h := congrArg ENNReal.toReal (schurFlagHaarPhysicalDensity_rankOne_eq_lintegral d pv a)
  rw [← crossoverRankOneHaarLatticeProfileMeasure_univ d pv a] at h
  have hEq : crossoverRankOneSpectralDensity l n a=(c*Z).toReal := h
  have hc₀ : 0<c := by unfold c schurFlagReferenceVolumeFactor; positivity
  have hc₁ : c≠⊤ := ENNReal.ofReal_ne_top
  have hZ₀ : Z≠0 := by
    intro h
    rw [h,mul_zero,ENNReal.toReal_zero] at hEq
    exact ha.ne' hEq
  have hZ₁ : Z≠⊤ := by
    intro h
    rw [h,ENNReal.mul_top hc₀.ne',ENNReal.toReal_top] at hEq
    exact ha.ne' hEq
  rw [hEq,ENNReal.ofReal_toReal (ENNReal.mul_ne_top hc₁ hZ₁)]
  change _=(c*Z)*(∫⁻ x,f x ∂Z⁻¹ • μ)
  rw [lintegral_smul_measure,smul_eq_mul,← mul_assoc (c*Z),mul_assoc c Z,Z.mul_inv_cancel hZ₀ hZ₁,mul_one]

set_option maxHeartbeats 11500000 in
theorem exists_lintegral_ginibreRankOneBulkWindowMassMoment_le {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (m : ℕ) :
    ∃ (W₀ : ℕ) (η : ℝ) (C : ℝ≥0∞),0<η ∧ C≠⊤ ∧
      ∀ {l n : ℕ},3≤l+1 → W₀≤1+n → (l+1:ℝ)/(1+n:ℕ)≤η →
      ∀ B : Set ℂ,MeasurableSet B → B⊆bulk δ →
      let W := 1+n
      let N := W*(l+1)
      let M (A : BandMatrix W (l+1)) (j : BandEigenvalueIndex W (l+1)) :=
        ENNReal.ofReal ((ginibreRankOneLatticeMassDeviation l
          (crossoverRankOneLatticeProfileOfMasses (markedBlockMass (orderedRightLine A j))))^m)
      (∫⁻ A : BandMatrix W (l+1),∑ j : BandEigenvalueIndex W (l+1),
        B.indicator (fun _ ↦ M A j) (orderedEigenvalues A j) ∂matrixLaw W (l+1))≤
        (volume B*ENNReal.ofReal (N:ℝ))*(C*ENNReal.ofReal ((Real.sqrt ((l+1:ℝ)/W))^m)) := by
  obtain ⟨W₁,η₁,C,hη₁,hC,H⟩ := exists_ginibreRankOnePalmBlockMassMoment hδ hδ' m
  obtain ⟨η₂,W₂,hη₂,HD⟩ := exists_ringGinibreOnePoint_bounds hδ hδ'
  let e := ENNReal.ofReal (3*Real.pi⁻¹/2)
  refine ⟨max W₁ W₂,min η₁ η₂,e*C,lt_min hη₁ hη₂,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC,?_⟩
  intro l n hL hWidth hh B hB hBulk W N M
  let I := crossoverRankOneRingSize l n
  let d := crossoverRankOneRingLayout l n
  let pv := schurFlagRingPivots d (by omega : 1≤1+n)
  let c := ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+(I-1)) 1)
  let f (x : C(unitInterval,ℝ)) := ENNReal.ofReal ((ginibreRankOneLatticeMassDeviation l x)^m)
  let F (p : ℂ×C(unitInterval,ℝ)) := B.indicator (fun _ ↦ f p.2) p.1
  let E := ENNReal.ofReal ((Real.sqrt ((l+1:ℝ)/W))^m)
  have hW : 0<W := by unfold W; omega
  have hN : 0<N := Nat.mul_pos hW l.succ_pos
  have hf : Measurable f := ((measurable_ginibreRankOneLatticeMassDeviation l).pow_const m).ennreal_ofReal
  have hF : Measurable F := (hf.comp measurable_snd).indicator (measurable_fst hB)
  have hSize : (l+1)*(1+n)=I-1+1 :=
    (Nat.sub_add_cancel (Nat.succ_le_of_lt (crossoverRankOneRingSize_pos l n))).symm
  have hComp : 1+(I-1)=I-1+1 := Nat.add_comm _ _
  have hCount := lintegral_crossoverRankOneLatticeProfileCount_eq hSize hComp F hF
  dsimp only at hCount
  let G (a : ℂ) := ∫⁻ x,f x ∂crossoverRankOneHaarLatticeProfileMeasure d pv a
  have hGI : (fun a : ℂ ↦ ∫⁻ x,F (a,x) ∂crossoverRankOneHaarLatticeProfileMeasure d pv a)=B.indicator G := by
    funext a
    by_cases ha : a∈B <;> simp [F,G,ha]
  rw [hCount]
  change c*(∫⁻ a : ℂ,∫⁻ x,F (a,x) ∂crossoverRankOneHaarLatticeProfileMeasure d pv a)≤_
  simp_rw [congrFun hGI]
  rw [lintegral_indicator hB,← lintegral_const_mul' _ _ (show c≠⊤ from ENNReal.ofReal_ne_top)]
  have hRatio : ((l+1:ℕ):ℝ)/W≤η₂ := by
    simpa only [W,Nat.cast_add,Nat.cast_one] using (hh.trans (min_le_right η₁ η₂))
  have hTest : ∀ᵐ a ∂(volume:Measure ℂ).restrict B,c*G a≤ENNReal.ofReal (N:ℝ)*((e*C)*E) := by
    filter_upwards [ae_restrict_mem hB] with a ha
    obtain ⟨hLo,hUp⟩ := HD hL ((le_max_right _ _).trans hWidth) hW hRatio a (hBulk ha)
    have hLo' : 0<crossoverRankOneSpectralDensity l n a := by
      rw [crossoverRankOneSpectralDensity_eq_ringGinibreOnePoint]
      exact mul_pos (Nat.cast_pos.mpr hN) ((show 0<Real.pi⁻¹/2 by positivity).trans_le hLo)
    have hUp' : ENNReal.ofReal (crossoverRankOneSpectralDensity l n a)≤ENNReal.ofReal (N:ℝ)*e := by
      rw [← ENNReal.ofReal_mul (Nat.cast_nonneg N),crossoverRankOneSpectralDensity_eq_ringGinibreOnePoint]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hUp (Nat.cast_nonneg N))
    have hPalm := (H hL ((le_max_left _ _).trans hWidth) (hh.trans (min_le_left _ _)) a (hBulk ha)).2
    change (∫⁻ x,f x ∂crossoverRankOneHaarLatticePalmMeasure d pv a)≤C*E at hPalm
    change c*(∫⁻ x,f x ∂crossoverRankOneHaarLatticeProfileMeasure d pv a)≤_
    rw [lintegral_crossoverRankOneHaarLatticeProfileMeasure_eq_Palm l n a hLo' f]
    exact (mul_le_mul' hUp' hPalm).trans_eq (by ac_rfl)
  refine (lintegral_mono_ae hTest).trans_eq ?_
  rw [lintegral_const,Measure.restrict_apply_univ]
  change (ENNReal.ofReal (N:ℝ)*((e*C)*E))*volume B=(volume B*ENNReal.ofReal (N:ℝ))*((e*C)*E)
  ac_rfl

end NHBandPoisson
