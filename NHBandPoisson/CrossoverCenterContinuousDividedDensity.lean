module

public import NHBandPoisson.CrossoverCenterCanonicalLimit
public import NHBandPoisson.SchurFlagCoareaRegularity
public import NHBandPoisson.CrossoverSpatialCoareaJacobians

/-! Pointwise identification of the finite normalized response with the
continuous Gaussian flag density, including repeated offsets. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

local notation "R[" k "," m "]" => Fin k ⊕ Fin m

theorem crossoverSpatialFiniteHaarResponse_zero_eq_haarDividedWeight {k m W L : ℕ}
    (d : R[k,m]≃Site W L) (q : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
    (σ : ℝ≥0) (u : ComplexUnitary R[k,m]) (z : Fin k→ℂ) (v : FlagLowerEntry k→ℂ) :
    crossoverSpatialFiniteHaarResponse d q σ 0 u z v =
      schurFlagHaarDividedWeight (schurFlagReindexedRingSupport d) q σ u z v := by
  have h : schurFlagRingShiftedSpectralMatrices (schurFlagUpperOfSpectral z v) (0 : Fin L→ℂ) =
      fun _ ↦ schurFlagUpperOfSpectral z v := by
    funext i
    rw [schurFlagRingShiftedSpectralMatrices,Pi.zero_apply,zero_smul,sub_zero]
  simp only [crossoverSpatialFiniteHaarResponse,Pi.zero_apply,Matrix.diagonal_zero,add_zero,h]
  rfl

private theorem schurFlagHaarDividedIntegral_eq_finiteFlagFormula {k m W L : ℕ}
    (d : R[k,m]≃Site W L) (q : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
    (hW : 0<W) (hN : k+m=L*W) (z : Fin k→ℂ) :
    let S := schurFlagReindexedRingSupport d
    let σ : ℝ≥0 := (6*(W:ℝ≥0))⁻¹
    ENNReal.ofReal (schurFlagReferenceVolumeFactor (k+m) k) *
      (∫⁻ v : FlagLowerEntry k→ℂ,∫⁻ u,schurFlagHaarDividedWeight S q σ u z v
        ∂complexUnitaryHaar R[k,m])=schurFlagFiniteDividedDensity d q z := by
  intro S σ
  let Q := fun u : ComplexUnitary R[k,m] ↦ schurFlagUnitaryColumns u
  let c := ENNReal.ofReal (((W:ℝ)/Real.pi)^(k*(k+m)))
  let f (u : ComplexUnitary R[k,m]) (v : FlagLowerEntry k→ℂ) :=
    ENNReal.ofReal (Real.exp (-(W:ℝ)*schurFlagRingSchurCost d (Q u) (schurFlagUpperOfSpectral z v)) /
      ∏ i : Fin L,(schurFlagRingBlockCovariance d (Q u) i).det.re ^ W) *
      schurFlagHaarDetMoment S q σ u z v
  have hI (v : FlagLowerEntry k→ℂ) :
      (∫⁻ u,schurFlagHaarDividedWeight S q σ u z v ∂complexUnitaryHaar R[k,m]) =
         c*∫⁻ u,f u v ∂complexUnitaryHaar R[k,m] := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding S q)] with u hu
    unfold schurFlagHaarDividedWeight f Q
    rw [schurFlagRowConstraintDensity_eq_ringBlockTrace d q hW _ _ hu,← hN,
      mul_div_assoc,ENNReal.ofReal_mul (by positivity : 0≤((W:ℝ)/Real.pi)^(k*(k+m)))]
    exact mul_assoc _ _ _
  simp_rw [hI,lintegral_const_mul' c _ ENNReal.ofReal_ne_top]
  unfold schurFlagFiniteDividedDensity
  rw [ENNReal.ofReal_mul (by unfold schurFlagReferenceVolumeFactor; positivity)]
  exact (mul_assoc _ _ _).symm

set_option maxHeartbeats 8500000 in
theorem crossoverSpatialFiniteDividedHaarTest_one_eq_finiteFlagFormula
    (k l m p : ℕ) (d : R[k+1,m]≃Site ((k+1)+p) (l+1))
    (hN : (k+1)+m=((k+1)+p)*(l+1)) (ξ : Fin (k+1)→ℂ) :
    let W := (k+1)+p
    let N := W*(l+1)
    let q := schurFlagRingPivots d (Nat.le_add_right (k+1) p)
    let c := crossoverSpatialMicroscopicScale l W
    crossoverSpatialFiniteDividedHaarTest k l m p d ξ 0 1 =
      (schurFlagFiniteDividedDensity d q (c • ξ)).toReal / ginibreMicroscopicDividedScale (k+1) N := by
  intro W N q c
  let S := schurFlagReindexedRingSupport d
  let σ := (6*(W:ℝ≥0))⁻¹
  let K := ENNReal.ofReal (((N:ℝ)/Real.pi)^Fintype.card (FlagLowerEntry (k+1)))
  let U := ComplexUnitary R[k+1,m]
  let P := FlagLowerEntry (k+1)→ℂ
  let ν := complexUnitaryHaar R[k+1,m]
  let η := crossoverSpatialStrictMeasure k
  let f (u : U) (v : P) := schurFlagHaarDividedWeight S q σ u (c • ξ) v
  let f₀ (p : U×P) := f p.1 p.2
  let read (p : U×P) : (U×(Fin (k+1)→ℂ))×P := ((p.1,c • ξ),p.2)
  have hRead : Measurable read := (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have hf := (measurable_schurFlagHaarDividedWeight S q σ).comp hRead
  change Measurable f₀ at hf
  let f₁ (p : U×P) := f p.1 (c • p.2)
  let shift (p : U×P) : U×P := (p.1,c • p.2)
  have hShift : Measurable shift := measurable_fst.prodMk (measurable_snd.const_smul c)
  have hf₁ := hf.comp hShift
  change Measurable f₁ at hf₁
  have hNW : 0<W := Nat.succ_pos k |>.trans_le (Nat.le_add_right _ _)
  have hN₀ : 0<N := Nat.mul_pos hNW (Nat.succ_pos _)
  have hK₀ : K≠0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hK₁ : K≠⊤ := ENNReal.ofReal_ne_top
  have hc : c=(((Real.sqrt (N:ℝ))⁻¹:ℝ):ℂ) := by unfold c crossoverSpatialMicroscopicScale N; push_cast; rw [mul_comm]
  have hStrict (u : U) : (∫⁻ v,f u (c • v) ∂η)=K*∫⁻ v,f u v := by
    let uv (v : P) : U×P := (u,v)
    have huv : Measurable uv := measurable_const.prodMk measurable_id
    have hfu := hf.comp huv
    change Measurable (f u) at hfu
    have hNreal : (0:ℝ)<(N:ℝ) := Nat.cast_pos.mpr hN₀
    rw [hc]
    exact (lintegral_crossoverSpatialMicroscopicStrictScale hNreal (f u) hfu).symm
  have hI : (∫⁻ p,f₁ p ∂ν.prod η)=K*(∫⁻ v : P,∫⁻ u : U,f u v ∂ν) := by
    rw [lintegral_prod _ hf₁.aemeasurable]
    change (∫⁻ u,∫⁻ v,f u (c • v) ∂η ∂ν)=_
    simp_rw [hStrict]
    have hF : Measurable (fun u : U ↦ ∫⁻ v : P,f u v) := hf.lintegral_prod_right'
    rw [lintegral_const_mul'' K hF.aemeasurable,← lintegral_prod _ hf.aemeasurable,
      lintegral_prod_symm _ hf.aemeasurable]
  have hFormula := schurFlagHaarDividedIntegral_eq_finiteFlagFormula d q hNW
    (hN.trans (Nat.mul_comm _ _)) (c • ξ)
  have hCard : (k+1)+m=N := hN
  dsimp only at hFormula
  rw [hCard] at hFormula
  have hOut :
      ENNReal.ofReal (schurFlagReferenceVolumeFactor N (k+1))*K⁻¹*(∫⁻ p,f₁ p ∂ν.prod η) =
        schurFlagFiniteDividedDensity d q (c • ξ) := by
    rw [hI,mul_assoc,← mul_assoc K⁻¹,ENNReal.inv_mul_cancel hK₀ hK₁,one_mul]
    exact hFormula
  unfold crossoverSpatialFiniteDividedHaarTest
  simp only [Pi.zero_apply,Pi.one_apply,mul_zero,mul_one]
  change (ENNReal.ofReal (schurFlagReferenceVolumeFactor N (k+1))*K⁻¹*
      (∫⁻ v : U×P,crossoverSpatialFiniteHaarResponse d q σ 0 v.1 (c • ξ) (c • v.2) ∂ν.prod η)).toReal /
      ginibreMicroscopicDividedScale (k+1) N = _
  simp_rw [crossoverSpatialFiniteHaarResponse_zero_eq_haarDividedWeight]
  exact congrArg (fun t : ℝ≥0∞ ↦ t.toReal/ginibreMicroscopicDividedScale (k+1) N) hOut

/-- The finite divided response is the continuous Schur density on the entire
spectral window once the mesh has reached the coarea regularity regime. -/
theorem continuous_crossoverCenterFiniteResponse (k l p : ℕ) (hL : 3≤l+1)
    (hW : schurFlagRegularityMinWidth (k+1)≤(k+1)+p) :
    Continuous (crossoverCenterFiniteResponse k l p (crossoverCenterFiniteResponseOrdering k l p)) := by
  let W := (k+1)+p
  let N := W*(l+1)
  let m := N-(k+1)
  let n := N-1
  let d := crossoverCenterFiniteResponseOrdering k l p
  let c := crossoverSpatialMicroscopicScale l W
  have hN : 0<N := Nat.mul_pos (Nat.succ_pos k |>.trans_le (Nat.le_add_right _ _)) (Nat.succ_pos l)
  have hSize : (l+1)*W=n+1 := by
    rw [Nat.mul_comm]
    change N=N-1+1
    omega
  have hRank : (k+1)+m=n+1 := by
    have h : k+1≤N := (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos l))
    unfold m n
    omega
  have hCard : (k+1)+m=N := by omega
  obtain ⟨J,hJ₀,hJ,⟨hk,hEq⟩,_⟩ :=
    bandSpectralFactorialIntensity_finite_continuous_flagFormula hSize hRank hL hW
  have hF : crossoverCenterFiniteResponse k l p d =
      fun ξ ↦ J (c • ξ)/ginibreMicroscopicDividedScale (k+1) N := by
    funext ξ
    have hD := crossoverSpatialFiniteDividedHaarTest_one_eq_finiteFlagFormula k l m p d hCard ξ
    have hJξ : ENNReal.ofReal (J (c • ξ)) =
        schurFlagFiniteDividedDensity d (schurFlagRingPivots d (Nat.le_add_right (k+1) p)) (c • ξ) :=
      hEq (c • ξ)
    dsimp only at hD
    rw [← hJξ,ENNReal.toReal_ofReal (hJ₀ _)] at hD
    exact hD
  rw [hF]
  exact (hJ.comp (continuous_const_smul c)).div_const _

theorem continuous_crossoverCenterCanonicalLimit_re (k : ℕ) {τ : ℝ} (hτ : 0<τ) :
    Continuous (fun ξ ↦ (crossoverCenterCanonicalLimit k hτ ξ).re) := by
  obtain ⟨L,hL,hRatio⟩ := crossoverCenterCanonicalLimit_aspectSchedule k hτ
  obtain ⟨_,_,hLim⟩ := crossoverCenterCanonicalLimit_convergence k L id hL tendsto_id hτ hRatio
  apply hLim.continuous
  apply Eventually.frequently
  filter_upwards [hL.eventually_ge_atTop 1,eventually_ge_atTop (schurFlagRegularityMinWidth (k+1))]
    with n hLn hn
  exact continuous_crossoverCenterFiniteResponse k (1+L n) n (by omega)
    (hn.trans (Nat.le_add_left _ _))


end NHBandPoisson
