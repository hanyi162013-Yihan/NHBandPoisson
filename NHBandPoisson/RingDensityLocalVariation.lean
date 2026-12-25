module

public import NHBandPoisson.RingKacRiceDensityIdentity
public import NHBandPoisson.GaussianHolomorphicTranslation
public import NHBandPoisson.FiniteDensityRegularity

/-! Lemma 4.2 for the one-point density of a periodic Gaussian box. -/

@[expose] public section

open MeasureTheory Metric
open scoped ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

private theorem ringKacRiceDensity_variation_ennreal (i : Site W ℓ) (z : ℂ) {R : ℝ} (hR : 0<R)
    (hScale : ((W*ℓ:ℕ):ℝ)*R^2≤4) {ζ : ℂ} (hζ : ‖ζ‖≤R/2) :
    let D := ringKacRiceDensity i
    let M := ∫⁻ w in ball z R, D w
    let C := gaussianHolomorphicDiskScale R
    let E := ENNReal.ofReal (124*(‖ζ‖/R)*C)*M
    D z≤ENNReal.ofReal C*M ∧ D (z+ζ)≤D z+E ∧ D z≤D (z+ζ)+E :=
  gaussianHolomorphicMixture_variation_at (ringFiberMeasure i) (ringFiberBaseWeight i) (ringFiberCost i)
    (ringFiberJacobian i) (measurable_ringFiberBaseWeight i) (measurable_ringFiberCost i)
    (measurable_ringFiberJacobian_joint i) (differentiable_ringFiberJacobian i) (ringFiberCost_nonneg i)
    z hR (fun p ↦ calc
      ringFiberCost i p*R^2≤(3*((W*ℓ:ℕ):ℝ))*R^2 :=
        mul_le_mul_of_nonneg_right (ringFiberCost_le i p) (sq_nonneg _)
      _ ≤ 24 := by linarith) hζ

private theorem lintegral_ringKacRiceDensity_ne_top (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ) :
    (∫⁻ w, ringKacRiceDensity i w)≠⊤ := by
  let μ := expectedSpectrum (matrixLaw W ℓ)
  have hμ : IsFiniteMeasure μ := by
    constructor
    unfold μ expectedSpectrum
    rw [Measure.finsetSum_apply]
    simp only [Measure.map_apply_of_aemeasurable (measurable_orderedEigenvalues.eval.aemeasurable) MeasurableSet.univ,
      Set.preimage_univ,measure_univ,Finset.sum_const]
    simp [nsmul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.natCast_lt_top _)
  rw [lintegral_congr_ae (ae_finiteRingDensity_eq_ringKacRiceDensity hW hℓ i).symm]
  have h := lintegral_finiteRingDensity_mul_test_eq hW (by omega : 0<ℓ) (fun _ ↦ 1) measurable_const
  simp only [mul_one,lintegral_const,one_mul] at h
  rw [h]
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast (Nat.mul_pos hW (by omega : 0<ℓ)).ne'))
    (measure_ne_top μ _)

private theorem ringKacRiceDensity_variation_real (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ)
    (z : ℂ) {R : ℝ} (hR : 0<R) (hScale : ((W*ℓ:ℕ):ℝ)*R^2≤4) {ζ : ℂ} (hζ : ‖ζ‖≤R/2) :
    let D := ringKacRiceDensity i
    let M := (∫⁻ w in ball z R, D w).toReal
    let C := gaussianHolomorphicDiskScale R
    (D z).toReal≤C*M ∧ |(D (z+ζ)).toReal-(D z).toReal|≤124*(‖ζ‖/R)*C*M := by
  let D := ringKacRiceDensity i
  let M := ∫⁻ w in ball z R, D w
  let C := gaussianHolomorphicDiskScale R
  let E := ENNReal.ofReal (124*(‖ζ‖/R)*C)*M
  have hC : 0≤C := gaussianHolomorphicDiskScale_nonneg R
  have hM : M≠⊤ := ne_top_of_le_ne_top (lintegral_ringKacRiceDensity_ne_top hW hℓ i) (lintegral_mono' Measure.restrict_le_self le_rfl)
  have hE : E≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM
  obtain ⟨h₀,h₁,h₂⟩ := ringKacRiceDensity_variation_ennreal i z hR hScale hζ
  change D z≤ENNReal.ofReal C*M at h₀
  change D (z+ζ)≤D z+E at h₁
  change D z≤D (z+ζ)+E at h₂
  have hTop : ENNReal.ofReal C*M≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM
  have hD₀ : D z≠⊤ := ne_top_of_le_ne_top hTop h₀
  have hD₁ : D (z+ζ)≠⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hD₀,hE⟩) h₁
  have hEReal : E.toReal=124*(‖ζ‖/R)*C*M.toReal := by
    unfold E
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  have h₃ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hD₀,hE⟩) h₁
  have h₄ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hD₁,hE⟩) h₂
  rw [ENNReal.toReal_add hD₀ hE,hEReal] at h₃
  rw [ENNReal.toReal_add hD₁ hE,hEReal] at h₄
  refine ⟨?_,abs_le.mpr ⟨by linarith only [h₄],by linarith only [h₃]⟩⟩
  have h₅ := ENNReal.toReal_mono hTop h₀
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC] using h₅

private theorem continuous_ringKacRiceDensity_toReal (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ) :
    Continuous (fun z ↦ (ringKacRiceDensity i z).toReal) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rw [Metric.continuousAt_iff]
  intro ε hε
  let N := ((W*ℓ:ℕ):ℝ)
  let R := 1/(N+1)
  have hN : 0≤N := by unfold N; positivity
  have hR : 0<R := by unfold R; positivity
  have hScale : N*R^2≤4 := by
    unfold R
    rw [div_pow,one_pow,mul_one_div]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg N])
  let B := 124*gaussianHolomorphicDiskScale R*(∫⁻ w in ball z R, ringKacRiceDensity i w).toReal
  have hB : 0≤B := by
    unfold B
    have := gaussianHolomorphicDiskScale_nonneg R
    positivity
  refine ⟨min (R/2) (ε*R/(B+1)),lt_min (by positivity) (by positivity),?_⟩
  intro x hx
  let ζ := x-z
  have hζ : ‖ζ‖≤R/2 := by
    simpa [ζ,dist_eq_norm] using (show dist x z<R/2 from hx.trans_le (min_le_left _ _)).le
  have hSmall : ‖ζ‖<ε*R/(B+1) := by
    simpa [ζ,dist_eq_norm] using hx.trans_le (min_le_right _ _)
  have hz : z+ζ=x := by unfold ζ; abel
  have hVar := (ringKacRiceDensity_variation_real hW hℓ i z hR hScale hζ).2
  rw [hz] at hVar
  change |(ringKacRiceDensity i x).toReal-(ringKacRiceDensity i z).toReal|≤_ at hVar
  change dist (ringKacRiceDensity i x).toReal (ringKacRiceDensity i z).toReal<ε
  rw [Real.dist_eq]
  refine hVar.trans_lt ?_
  have hlt : (‖ζ‖/R)*(B+1)<ε := by
    have hBR : 0<B+1 := by positivity
    have hMul := (lt_div_iff₀ hBR).mp hSmall
    rw [show (‖ζ‖/R)*(B+1)=(‖ζ‖*(B+1))/R by ring]
    exact (div_lt_iff₀ hR).mpr hMul
  calc
    _ = (‖ζ‖/R)*B := by unfold B; ring
    _ ≤ (‖ζ‖/R)*(B+1) := by gcongr; linarith
    _ < ε := hlt

theorem finiteRingDensity_toReal_eq_ringKacRiceDensity (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ) :
    (fun z ↦ (finiteRingDensity W ℓ z).toReal)=(fun z ↦ (ringKacRiceDensity i z).toReal) :=
  Measure.eq_of_ae_eq ((ae_finiteRingDensity_eq_ringKacRiceDensity hW hℓ i).mono fun _ h ↦ congrArg ENNReal.toReal h)
    (continuous_finiteRingDensity_toReal hW (by omega)) (continuous_ringKacRiceDensity_toReal hW hℓ i)

theorem finiteRingDensity_local_variation (hW : 0<W) (hℓ : 4≤ℓ)
    (z : ℂ) {R : ℝ} (hR : 0<R) (hScale : ((W*ℓ:ℕ):ℝ)*R^2≤4) {ζ : ℂ} (hζ : ‖ζ‖≤R/2) :
    let d (x : ℂ) := (finiteRingDensity W ℓ x).toReal
    let avg := (∫ x in ball z R, d x)/(Real.pi*R^2)
    d z≤(8*Real.exp 24/3)*avg ∧
      |d (z+ζ)-d z|≤(992*Real.exp 24/3)*(‖ζ‖/R)*avg := by
  let i : Site W ℓ := (⟨0,by omega⟩,⟨0,hW⟩)
  let d (x : ℂ) := (finiteRingDensity W ℓ x).toReal
  let D := ringKacRiceDensity i
  let C := gaussianHolomorphicDiskScale R
  let A := ∫ x in ball z R, d x
  have hd : Continuous d := continuous_finiteRingDensity_toReal hW (by omega)
  have hcount := ringKacRiceDensity_variation_real hW hℓ i z hR hScale hζ
  have hEq : d=fun w ↦ (D w).toReal := finiteRingDensity_toReal_eq_ringKacRiceDensity hW hℓ i
  have hD (x : ℂ) : finiteRingDensity W ℓ x≠⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast (Nat.mul_pos hW (by omega : 0<ℓ)).ne'))
      (gaussianSpectrumDensity_ne_top _ (traceShiftVariance_pos hW (by omega)) x)
  have hA : (∫⁻ w in ball z R, D w).toReal=A := by
    have hμ := (ae_finiteRingDensity_eq_ringKacRiceDensity hW hℓ i).symm
    rw [lintegral_congr_ae (ae_restrict_of_ae hμ)]
    unfold A d
    symm
    have hN : ∀ᵐ x ∂(volume : Measure ℂ).restrict (ball z R), 0≤(finiteRingDensity W ℓ x).toReal :=
      ae_of_all _ (fun _ ↦ ENNReal.toReal_nonneg)
    rw [integral_eq_lintegral_of_nonneg_ae hN hd.aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun x ↦ ENNReal.ofReal_toReal (hD x)
  obtain ⟨h₀,h₁⟩ := hcount
  change (D z).toReal≤C*(∫⁻ w in ball z R, D w).toReal at h₀
  change |(D (z+ζ)).toReal-(D z).toReal|≤124*(‖ζ‖/R)*C*(∫⁻ w in ball z R, D w).toReal at h₁
  rw [hA] at h₀ h₁
  refine ⟨?_,?_⟩
  · change d z≤_
    rw [hEq]
    refine h₀.trans_eq ?_
    unfold C gaussianHolomorphicDiskScale
    ring
  · change |d (z+ζ)-d z|≤_
    rw [hEq]
    refine h₁.trans_eq ?_
    unfold C gaussianHolomorphicDiskScale
    ring

end NHBandPoisson
