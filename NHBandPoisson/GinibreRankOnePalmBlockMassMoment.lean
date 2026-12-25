module

public import NHBandPoisson.GinibreRankOneHaarMassMoment
public import NHBandPoisson.GinibreRankOnePalmMassReadout

/-! The finite right Palm block masses satisfy the first fixed-power
moment bound in Corollary 1.6. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

set_option maxHeartbeats 11000000 in
theorem exists_ginibreRankOnePalmBlockMassMoment {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (m : ℕ) :
    ∃ (W₀ : ℕ) (η : ℝ) (C : ℝ≥0∞),0<η ∧ C≠⊤ ∧
      ∀ {l n : ℕ},3≤l+1 → W₀≤1+n → (l+1:ℝ)/(1+n:ℕ)≤η → ∀ a∈bulk δ,
      let d := crossoverRankOneRingLayout l n
      let p := schurFlagRingPivots d (by omega : 1≤1+n)
      let μ := crossoverRankOneHaarLatticePalmMeasure d p a
      IsProbabilityMeasure μ ∧
        (∫⁻ x,ENNReal.ofReal ((ginibreRankOneLatticeMassDeviation l x)^m) ∂μ)≤
          C*ENNReal.ofReal ((Real.sqrt ((l+1:ℝ)/(1+n:ℕ)))^m) := by
  obtain ⟨W₁,η₁,C,hη₁,hC,Hmass⟩ := exists_ginibreRankOneHaarMassMoment hδ hδ' m
  obtain ⟨η₂,W₂,hη₂,Hden⟩ := exists_ringGinibreOnePoint_bounds hδ hδ'
  let β := Real.pi⁻¹/2
  have hβ : 0<β := by unfold β; positivity
  let K := ENNReal.ofReal β⁻¹*C
  refine ⟨max W₁ W₂,min η₁ η₂,K,lt_min hη₁ hη₂,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC,?_⟩
  intro l n hL hW hh a ha d p μ
  let W := 1+n
  let N := W*(l+1)
  let R := Fin 1⊕Fin (crossoverRankOneRingSize l n-1)
  let f (x : C(unitInterval,ℝ)) := ENNReal.ofReal ((ginibreRankOneLatticeMassDeviation l x)^m)
  let μ₀ := crossoverRankOneHaarLatticeProfileMeasure d p a
  let I := ∫⁻ x,f x ∂μ₀
  let Z := μ₀ univ
  let c := ENNReal.ofReal (schurFlagReferenceVolumeFactor N 1)
  let E := ENNReal.ofReal ((Real.sqrt ((l+1:ℝ)/W))^m)
  have hWpos : 0<W := by unfold W; omega
  have hN : 0<N := Nat.mul_pos hWpos l.succ_pos
  have hf : Measurable f := ((measurable_ginibreRankOneLatticeMassDeviation l).pow_const m).ennreal_ofReal
  have hRatio : ((l+1:ℕ):ℝ)/W≤η₂ := by
    simpa only [Nat.cast_add,Nat.cast_one,W] using (hh.trans (min_le_right η₁ η₂))
  have hDen := (Hden hL ((le_max_right _ _).trans hW) hWpos hRatio a ha).1
  have hSpectral : (N:ℝ)*β≤crossoverRankOneSpectralDensity l n a := by
    rw [crossoverRankOneSpectralDensity_eq_ringGinibreOnePoint]
    exact mul_le_mul_of_nonneg_left hDen (Nat.cast_nonneg N)
  have hSpectralPos : 0<crossoverRankOneSpectralDensity l n a :=
    (mul_pos (Nat.cast_pos.mpr hN) hβ).trans_le hSpectral
  have hProb : IsProbabilityMeasure μ :=
    isProbabilityMeasure_crossoverRankOneHaarLatticePalmMeasure_of_density_ne_zero l n a hSpectralPos.ne'
  have hSize : 1+(crossoverRankOneRingSize l n-1)=N := by
    rw [Nat.add_comm, Nat.sub_add_cancel (Nat.succ_le_of_lt (crossoverRankOneRingSize_pos l n))]
    unfold crossoverRankOneRingSize N W
    exact Nat.mul_comm _ _
  have hd := congrArg ENNReal.toReal (schurFlagHaarPhysicalDensity_rankOne_eq_lintegral d p a)
  rw [hSize,← crossoverRankOneHaarLatticeProfileMeasure_univ d p a] at hd
  have hZ : crossoverRankOneSpectralDensity l n a=(c*Z).toReal := hd
  have hc : 0<c := by unfold c schurFlagReferenceVolumeFactor; positivity
  have hc' : c≠⊤ := ENNReal.ofReal_ne_top
  have hZ₀ : Z≠0 := by
    intro h
    rw [h,mul_zero,ENNReal.toReal_zero] at hZ
    exact hSpectralPos.ne' hZ
  have hZ₁ : Z≠⊤ := by
    intro h
    rw [h,ENNReal.mul_top hc.ne',ENNReal.toReal_top] at hZ
    exact hSpectralPos.ne' hZ
  have hDenENN : ENNReal.ofReal (N:ℝ)*ENNReal.ofReal β≤c*Z := by
    rw [← ENNReal.ofReal_mul (Nat.cast_nonneg N),← ENNReal.ofReal_toReal (ENNReal.mul_ne_top hc' hZ₁),← hZ]
    exact ENNReal.ofReal_le_ofReal hSpectral
  let ρ := crossoverRankOneHaarProfileWeight d p a
  let D := ENNReal.ofReal ((l+1:ℝ)^m)
  have hI₁ : I≠⊤ := by
    rw [show I=_ from lintegral_crossoverRankOneHaarLatticeProfileMeasure d p a hf]
    have hBound : ∀ᵐ u ∂complexUnitaryHaar R, f (crossoverRankOneLatticeProfileOfMasses
        (crossoverRankOneSchurBlockMass d u))≤D := by
      filter_upwards [ae_ginibreRankOneLatticeMassDeviation_readout d] with u hu
      unfold f D
      rw [hu]
      have hDev : ginibreRankOneBlockMassDev d u≤(l:ℝ)+1 :=
        (ginibreRankOneBlockMassDev_le d u).trans_eq (Nat.cast_succ l)
      have hNonneg : 0≤ginibreRankOneBlockMassDev d u := norm_nonneg _
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hNonneg hDev m)
    have H : (∫⁻ u,ρ u*f (crossoverRankOneLatticeProfileOfMasses (crossoverRankOneSchurBlockMass d u))
        ∂complexUnitaryHaar R)≤∫⁻ u,ρ u*D ∂complexUnitaryHaar R :=
      lintegral_mono_ae (hBound.mono fun u hu ↦ mul_le_mul' le_rfl hu)
    have hρ : Measurable ρ := measurable_crossoverRankOneHaarProfileWeight d p a
    have hD : D≠⊤ := ENNReal.ofReal_ne_top
    have hL : (∫⁻ u,ρ u*D ∂complexUnitaryHaar R)=Z*D := by
      rw [lintegral_mul_const D hρ]
      congr 1
      exact (crossoverRankOneHaarLatticeProfileMeasure_univ d p a).symm
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hZ₁ hD) (H.trans_eq hL)
  have hRaw := Hmass hL ((le_max_left _ _).trans hW) (hh.trans (min_le_left _ _)) d p a ha
  dsimp only at hRaw
  rw [ginibreRankOneHaarMassMoment_eq_profile_lintegral d p a m] at hRaw
  have hNum : c*I≤ENNReal.ofReal (N:ℝ)*(C*E) := by
    change ‖((c*I).toReal:ℂ)‖ₑ≤ENNReal.ofReal (N:ℝ)*(C*E) at hRaw
    rwa [← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ENNReal.mul_ne_top hc' hI₁)] at hRaw
  have hβ₁ : ENNReal.ofReal β*ENNReal.ofReal β⁻¹=1 := by
    rw [← ENNReal.ofReal_mul hβ.le,mul_inv_cancel₀ hβ.ne',ENNReal.ofReal_one]
  have hIZ : I≤Z*(K*E) := by
    apply (ENNReal.mul_le_mul_iff_right hc.ne' hc').mp
    calc
      c*I ≤ ENNReal.ofReal (N:ℝ)*(C*E) := hNum
      _ = (ENNReal.ofReal (N:ℝ)*ENNReal.ofReal β)*(K*E) := by
        unfold K
        rw [show ∀ b x y z v : ℝ≥0∞,b*x*(y*z*v)=b*((x*y)*(z*v)) from fun _ _ _ _ _ ↦ by ac_rfl]
        rw [hβ₁,one_mul]
      _ ≤ c*Z*(K*E) := mul_le_mul' hDenENN le_rfl
      _ = c*(Z*(K*E)) := mul_assoc _ _ _
  refine ⟨hProb,?_⟩
  change (∫⁻ x,f x ∂Z⁻¹ • μ₀)≤K*E
  rw [lintegral_smul_measure,smul_eq_mul]
  exact (mul_le_mul' le_rfl hIZ).trans_eq (by rw [← mul_assoc,ENNReal.inv_mul_cancel hZ₀ hZ₁,one_mul])

set_option maxHeartbeats 5100000 in
theorem exists_ginibreRankOnePalmBlockMass_eLpNorm {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1)
    {p : ℝ≥0∞} (hp : p≠⊤) :
    ∃ (W₀ : ℕ) (η : ℝ) (C : ℝ≥0∞),0<η ∧ C≠⊤ ∧
      ∀ {l n : ℕ},3≤l+1 → W₀≤1+n → (l+1:ℝ)/(1+n:ℕ)≤η → ∀ a∈bulk δ,
      let d := crossoverRankOneRingLayout l n
      let pv := schurFlagRingPivots d (by omega : 1≤1+n)
      let μ := crossoverRankOneHaarLatticePalmMeasure d pv a
      IsProbabilityMeasure μ ∧
        eLpNorm (ginibreRankOneLatticeMassDeviation l) p μ≤
          C*ENNReal.ofReal (Real.sqrt ((l+1:ℝ)/(1+n:ℕ))) := by
  let m := ⌈p.toReal⌉₊+1
  have hm : 0<m := Nat.succ_pos _
  have hpM : p≤(m:ℝ≥0∞) := by
    apply (ENNReal.toReal_le_toReal hp (ENNReal.natCast_ne_top m)).mp
    rw [ENNReal.toReal_natCast]
    exact (Nat.le_ceil _).trans (by unfold m; push_cast; linarith)
  obtain ⟨W₀,η,C,hη,hC,H⟩ := exists_ginibreRankOnePalmBlockMassMoment hδ hδ' m
  have hr : 0≤1/(m:ℝ) := by positivity
  refine ⟨W₀,η,C^(1/(m:ℝ)),hη,ENNReal.rpow_ne_top_of_nonneg hr hC,?_⟩
  intro l n hL hW hh a ha d pv μ
  obtain ⟨hμ,hM⟩ := H hL hW hh a ha
  let _ : IsProbabilityMeasure μ := hμ
  let f := ginibreRankOneLatticeMassDeviation l
  let r := Real.sqrt ((l+1:ℝ)/(1+n:ℕ))
  have hf : Measurable f := measurable_ginibreRankOneLatticeMassDeviation l
  have hNorm (x : C(unitInterval,ℝ)) : ‖f x‖ₑ^(m:ℝ)=ENNReal.ofReal (f x^m) := by
    have hPos : 0≤f x := norm_nonneg _
    rw [← ofReal_norm,Real.norm_of_nonneg hPos,ENNReal.rpow_natCast,ENNReal.ofReal_pow hPos]
  have hNat : eLpNorm f (m:ℝ≥0∞) μ=(∫⁻ x,ENNReal.ofReal (f x^m) ∂μ)^(1/(m:ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by exact_mod_cast hm.ne') (ENNReal.natCast_ne_top m)
      hf.aestronglyMeasurable,ENNReal.toReal_natCast]
    simp only [hNorm]
  refine ⟨hμ,(eLpNorm_le_eLpNorm_of_exponent_le hpM).trans ?_⟩
  rw [hNat]
  refine (ENNReal.rpow_le_rpow hM hr).trans_eq ?_
  change (C*ENNReal.ofReal (r^m))^(1/(m:ℝ))=_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr,ENNReal.ofReal_pow (Real.sqrt_nonneg _),← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul,show (m:ℝ)*(1/(m:ℝ))=1 by field_simp [(Nat.cast_ne_zero.mpr hm.ne')],ENNReal.rpow_one]

end NHBandPoisson
