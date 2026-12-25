module

public import NHBandPoisson.GinibreRightPalmHermitianMoment
public import NHBandPoisson.GinibreFullPalmBlockMassMoment
public import NHBandPoisson.GinibreFullHaarPalmProbability

/-! The two bounds in (1.3) hold under the original right one-point
eigenline law for every finite moment exponent. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

theorem eLpNorm_le_of_lintegral_abs_pow_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X→ℝ} (hf : Measurable f)
    {m : ℕ} (hm : 0<m) {p : ℝ≥0∞} (hp : p≤(m:ℝ≥0∞)) {C : ℝ≥0∞}
    {s : ℝ} (hs : 0≤s)
    (h : (∫⁻ x,ENNReal.ofReal (|f x|^m) ∂μ)≤C*ENNReal.ofReal (s^m)) :
    eLpNorm f p μ≤C^(1/(m:ℝ))*ENNReal.ofReal s := by
  have hr : 0≤1/(m:ℝ) := by positivity
  have hNorm (x : X) : ‖f x‖ₑ^(m:ℝ)=ENNReal.ofReal (|f x|^m) := by
    rw [← ofReal_norm,Real.norm_eq_abs,ENNReal.rpow_natCast,ENNReal.ofReal_pow (abs_nonneg _)]
  have hNat : eLpNorm f (m:ℝ≥0∞) μ=(∫⁻ x,ENNReal.ofReal (|f x|^m) ∂μ)^(1/(m:ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by exact_mod_cast hm.ne') (ENNReal.natCast_ne_top m)
      hf.aestronglyMeasurable,ENNReal.toReal_natCast]
    simp only [hNorm]
  refine (eLpNorm_le_eLpNorm_of_exponent_le hp).trans (hNat.trans_le ?_)
  refine (ENNReal.rpow_le_rpow h hr).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr,ENNReal.ofReal_pow hs,← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul,show (m:ℝ)*(1/(m:ℝ))=1 by field_simp [(Nat.cast_ne_zero.mpr hm.ne')],ENNReal.rpow_one]

set_option maxHeartbeats 8100000 in
theorem exists_ginibreRightPalmQUE_eLpNorm {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1)
    {p : ℝ≥0∞} (hp : p≠⊤) :
    ∃ (W₀ : ℕ) (η : ℝ) (C : ℝ≥0∞),0<η ∧ C≠⊤ ∧
      ∀ {l n : ℕ},3≤l+1 → W₀≤1+n → (l+1:ℝ)/(1+n:ℕ)≤η → ∀ a∈bulk δ,
      ∀ (A : BandMatrix (1+n) (l+1)),A.IsHermitian → ‖A‖≤1 →
      let d := crossoverRankOneRingLayout l n
      let q := schurFlagRingPivots d (by omega : 1≤1+n)
      let N := ((1+n:ℕ):ℝ)*(l+1)
      let μ := ginibreRankOneFullHaarPalm d q a
      IsProbabilityMeasure μ ∧
        eLpNorm (fun x ↦ ginibreEigenlineBlockMassDeviation x.2) p μ+
          eLpNorm (fun x ↦ ginibreEigenlineHermitianForm A x.2-A.trace.re/N) p μ≤
            C*ENNReal.ofReal (Real.sqrt ((l+1:ℝ)/(1+n:ℕ))) := by
  let r := ⌈p.toReal⌉₊
  let m := 2*(r+1)
  have hm : 0<m := by unfold m; positivity
  have hpM : p≤(m:ℝ≥0∞) := by
    apply (ENNReal.toReal_le_toReal hp (ENNReal.natCast_ne_top m)).mp
    rw [ENNReal.toReal_natCast]
    exact (Nat.le_ceil _).trans (show (r:ℝ)≤(m:ℝ) by
      unfold m
      push_cast
      linarith only [show (0:ℝ)≤(r:ℝ) from Nat.cast_nonneg _])
  obtain ⟨W₁,η₁,C₁,hη₁,hC₁,H₁⟩ := exists_ginibreRankOneHaarMassPalm_moment_le hδ hδ' m
  obtain ⟨W₂,η₂,C₂,hη₂,hC₂,H₂⟩ := exists_ginibreRightPalmHermitian_evenMoment_le hδ hδ' r
  obtain ⟨η₃,W₃,hη₃,H₃⟩ := exists_ringGinibreOnePoint_bounds hδ hδ'
  let C := C₁^(1/(m:ℝ))+C₂^(1/(m:ℝ))
  have hr : 0≤1/(m:ℝ) := by positivity
  have hC : C≠⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.rpow_ne_top_of_nonneg hr hC₁,ENNReal.rpow_ne_top_of_nonneg hr hC₂⟩
  refine ⟨max (max W₁ W₂) W₃,min (min η₁ η₂) η₃,C,lt_min (lt_min hη₁ hη₂) hη₃,hC,?_⟩
  intro l n hL hW hh a ha A hA hContract d q N μ
  let s := Real.sqrt ((l+1:ℝ)/(1+n:ℕ))
  let f (x : EigenpairMark (1+n) (l+1)) := ginibreEigenlineBlockMassDeviation x.2
  let g (x : EigenpairMark (1+n) (l+1)) := ginibreEigenlineHermitianForm A x.2-A.trace.re/N
  have hf : Measurable f := measurable_ginibreEigenlineBlockMassDeviation.comp measurable_snd
  have hg : Measurable g := ((continuous_ginibreEigenlineHermitianForm A).measurable.comp measurable_snd).sub_const _
  have hA₀ : 0<crossoverRankOneSpectralDensity l n a := by
    have hRatio : ((l+1:ℕ):ℝ)/(1+n:ℕ)≤η₃ := by
      simpa only [Nat.cast_succ] using (hh.trans (min_le_right (min η₁ η₂) η₃))
    obtain ⟨hLo,_⟩ := H₃ hL ((le_max_right _ _).trans hW) (by omega : 0<1+n)
      hRatio a ha
    rw [crossoverRankOneSpectralDensity_eq_ringGinibreOnePoint]
    exact mul_pos (by positivity) ((show 0<Real.pi⁻¹/2 by positivity).trans_le hLo)
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_ginibreRankOneFullHaarPalm l n a hA₀.ne'
  let _ : IsProbabilityMeasure μ := hμ
  have hM₁ : (∫⁻ x,ENNReal.ofReal (|f x|^m) ∂μ)≤C₁*ENNReal.ofReal (s^m) := by
    have hEq (x : EigenpairMark (1+n) (l+1)) : |f x|=f x := abs_of_nonneg (norm_nonneg _)
    simp_rw [hEq]
    change (∫⁻ x,ENNReal.ofReal (ginibreEigenlineBlockMassDeviation x.2^m) ∂ginibreRankOneFullHaarPalm d q a)≤_
    rw [lintegral_ginibreRankOneFullHaarPalm_mass_pow]
    exact (H₁ hL ((le_max_left _ _).trans ((le_max_left _ _).trans hW))
      (hh.trans ((min_le_left _ _).trans (min_le_left _ _))) a ha).2
  have hM₂ : (∫⁻ x,ENNReal.ofReal (|g x|^m) ∂μ)≤C₂*ENNReal.ofReal (s^m) :=
    H₂ hL ((le_max_right _ _).trans ((le_max_left _ _).trans hW))
      (hh.trans ((min_le_left _ _).trans (min_le_right _ _))) a ha A hA hContract
  refine ⟨hμ,?_⟩
  change eLpNorm f p μ+eLpNorm g p μ≤C*ENNReal.ofReal s
  rw [show C*ENNReal.ofReal s=C₁^(1/(m:ℝ))*ENNReal.ofReal s+C₂^(1/(m:ℝ))*ENNReal.ofReal s from add_mul _ _ _]
  exact add_le_add (eLpNorm_le_of_lintegral_abs_pow_le μ hf hm hpM (Real.sqrt_nonneg _) hM₁)
    (eLpNorm_le_of_lintegral_abs_pow_le μ hg hm hpM (Real.sqrt_nonneg _) hM₂)

end NHBandPoisson
