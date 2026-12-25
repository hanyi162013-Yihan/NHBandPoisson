module

public import NHBandPoisson.SchurFlagFiniteFormula
public import NHBandPoisson.RingGinibreLimitFromCorrelations
public import NHBandPoisson.ComplexTupleVolume

/-! Change from the physical eigenvalue coordinates to their microscopic unfolding. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

private def schurFlagUnfolding (k : ℕ) {s : ℝ} (hs : 0 < s) (a : ℂ) :
    (Fin k → ℂ) ≃ᵐ (Fin k → ℂ) :=
  (MeasurableEquiv.addRight (fun _ ↦ -a)).trans (MeasurableEquiv.smul₀ s hs.ne')

private theorem schurFlagUnfolding_apply {k : ℕ} {s : ℝ}
    (hs : 0 < s) (a : ℂ) (x : Fin k → ℂ) :
    schurFlagUnfolding k hs a x = fun i ↦ (s:ℂ)*(x i-a) := by
  funext i
  change s • (x i + -a) = _
  rw [Complex.real_smul,sub_eq_add_neg]

private theorem schurFlagUnfolding_symm_apply {k : ℕ} {s : ℝ}
    (hs : 0 < s) (a : ℂ) (x : Fin k → ℂ) :
    (schurFlagUnfolding k hs a).symm x = fun i ↦ a + (s⁻¹:ℝ) • x i := by
  funext i
  change s⁻¹ • x i + -(-a) = _
  rw [neg_neg,add_comm]

private theorem volume_map_schurFlagUnfolding (k : ℕ) {s : ℝ} (hs : 0 < s) (a : ℂ) :
    (volume : Measure (Fin k → ℂ)).map (schurFlagUnfolding k hs a) =
      ENNReal.ofReal ((s^(2*k))⁻¹) • volume := by
  change (volume : Measure (Fin k → ℂ)).map ((s • ·) ∘ (· + fun _ ↦ -a)) = _
  rw [← Measure.map_map (measurable_const_smul s) (measurable_add_const _),
    map_add_right_eq_self, volume_map_complexTuple_smul k hs]

private theorem map_withDensity_schurFlagUnfolding {k : ℕ} {s : ℝ} (hs : 0 < s)
    (a : ℂ) {f : (Fin k → ℂ) → ℝ≥0∞} (hf : Measurable f) :
    (volume.withDensity f).map (schurFlagUnfolding k hs a) =
      volume.withDensity (fun x ↦ ENNReal.ofReal ((s^(2*k))⁻¹) *
        f (fun i ↦ a + (s⁻¹:ℝ) • x i)) := by
  let e := schurFlagUnfolding k hs a
  have hG : Measurable (f ∘ e.symm) := hf.comp e.symm.measurable
  apply Measure.ext_of_lintegral
  intro g hg
  have hge : Measurable (fun x ↦ g (e x)) := hg.comp e.measurable
  rw [lintegral_map hg e.measurable,lintegral_withDensity_eq_lintegral_mul _ hf hge]
  have hJ : Measurable (fun y ↦ ENNReal.ofReal ((s^(2*k))⁻¹) * f (e.symm y)) :=
    measurable_const.mul hG
  have hS := schurFlagUnfolding_symm_apply (k := k) hs a
  simp_rw [← hS]
  rw [lintegral_withDensity_eq_lintegral_mul _ hJ hg]
  change (∫⁻ x, f x * g (e x)) =
    ∫⁻ y, (ENNReal.ofReal ((s^(2*k))⁻¹) * (f ∘ e.symm) y) * g y
  let h (y : Fin k → ℂ) := f (e.symm y)*g y
  have hh : Measurable h := hG.mul hg
  calc
    _ = ∫⁻ x, h (e x) := by
      apply lintegral_congr
      intro x
      simp only [h,e.symm_apply_apply]
    _ = ∫⁻ y, h y ∂(volume : Measure (Fin k → ℂ)).map e :=
      (lintegral_map hh e.measurable).symm
    _ = _ := by
      rw [volume_map_schurFlagUnfolding,lintegral_smul_measure,smul_eq_mul,
        ← lintegral_const_mul _ hh]
      apply lintegral_congr
      intro y
      exact (mul_assoc _ _ _).symm

private theorem bandSpectralFactorialIntensity_eq_map_unfolding {W L k : ℕ}
    (μ : Measure (BandMatrix W L)) {s : ℝ} (hs : 0 < s) (a : ℂ) :
    bandSpectralFactorialIntensity μ k s a =
      (bandSpectralFactorialIntensity μ k 1 0).map (schurFlagUnfolding k hs a) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hF : Measurable (fun x ↦ f (schurFlagUnfolding k hs a x)) :=
    hf.comp (schurFlagUnfolding k hs a).measurable
  rw [lintegral_map hf (schurFlagUnfolding k hs a).measurable,
    lintegral_bandSpectralFactorialIntensity μ s a hf,
    lintegral_bandSpectralFactorialIntensity μ 1 0 hF]
  simp only [schurFlagUnfolding_apply,Complex.ofReal_one,one_mul,sub_zero]

theorem squaredVandermonde_translate_smul {k : ℕ} (x : Fin k → ℂ)
    {s : ℝ} (hs : 0 ≤ s) (a : ℂ) :
    squaredVandermonde (fun i ↦ a + s • x i) = s^(k*(k-1)) * squaredVandermonde x := by
  have hMat : Matrix.vandermonde (fun i ↦ (s:ℂ)*x i) =
      Matrix.vandermonde x * Matrix.diagonal (fun j : Fin k ↦ (s:ℂ)^j.val) := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.vandermonde_apply,Matrix.vandermonde_apply,mul_pow,mul_comm]
  have hSum : (∑ j : Fin k, j.val)*2 = k*(k-1) := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ j),Finset.sum_range_id_mul_two]
  unfold squaredVandermonde
  simp only [add_comm a,Matrix.det_vandermonde_add,Complex.real_smul]
  rw [hMat,Matrix.det_mul,Matrix.det_diagonal,Finset.prod_pow_eq_pow_sum,norm_mul,norm_pow,
    Complex.norm_real,Real.norm_of_nonneg hs,mul_pow,← pow_mul,hSum,mul_comm]

def schurFlagUnfoldedFlagDensity {W L k m : ℕ} (d : Fin k ⊕ Fin m ≃ Site W L)
    (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (s : ℝ) (a : ℂ) (x : Fin k → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (s⁻¹^(k*(k+1))) * (ENNReal.ofReal (squaredVandermonde x) *
    schurFlagFiniteDividedDensity d q (fun i ↦ a + s⁻¹ • x i))

private theorem schurFlagUnfoldedFlagDensity_eq_haar {W L k m : ℕ} (d : Fin k ⊕ Fin m ≃ Site W L)
    (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (hW : 0 < W) (hN : k+m = L*W) {s : ℝ} (hs : 0 < s) (a : ℂ) (x : Fin k → ℂ) :
    ENNReal.ofReal ((s^(2*k))⁻¹) *
        schurFlagHaarPhysicalDensity (schurFlagReindexedRingSupport d) q ((6*(W:ℝ≥0))⁻¹)
          (fun i ↦ a + s⁻¹ • x i) =
      schurFlagUnfoldedFlagDensity d q s a x := by
  unfold schurFlagUnfoldedFlagDensity
  rw [schurFlagHaarPhysicalDensity_eq_finiteFlagFormula d q hW hN]
  change ENNReal.ofReal ((s^(2*k))⁻¹) *
        (ENNReal.ofReal (squaredVandermonde (fun i ↦ a + s⁻¹ • x i)) * _) = _
  rw [squaredVandermonde_translate_smul x (inv_nonneg.mpr hs.le),
    ENNReal.ofReal_mul (by positivity),← mul_assoc,← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),← inv_pow,← pow_add]
  have hExp : 2*k + k*(k-1) = k*(k+1) := by
    cases k with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring
  rw [hExp,mul_assoc]

theorem measurable_schurFlagUnfoldedFlagDensity {W L k m : ℕ} (d : Fin k ⊕ Fin m ≃ Site W L)
    (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (hW : 0 < W) (hN : k+m = L*W) {s : ℝ} (hs : 0 < s) (a : ℂ) :
    Measurable (schurFlagUnfoldedFlagDensity d q s a) := by
  have hA : Measurable (fun x : Fin k → ℂ ↦ fun i ↦ a + s⁻¹ • x i) :=
    measurable_pi_iff.mpr (fun i ↦ by
      have hi : Continuous (fun x : Fin k → ℂ ↦ x i) := continuous_apply i
      exact ((hi.const_smul s⁻¹).const_add a).measurable)
  let f := schurFlagHaarPhysicalDensity (schurFlagReindexedRingSupport d) q ((6*(W:ℝ≥0))⁻¹)
  have hf : Measurable f := measurable_schurFlagHaarPhysicalDensity _ _ _
  have he : schurFlagUnfoldedFlagDensity d q s a = fun x ↦ ENNReal.ofReal ((s^(2*k))⁻¹) *
      f (fun i ↦ a + s⁻¹ • x i) := funext fun x ↦
        (schurFlagUnfoldedFlagDensity_eq_haar d q hW hN hs a x).symm
  rw [he]
  exact measurable_const.mul (hf.comp hA)

/-- The physical coarea density after affine unfolding, with the entire Vandermonde
    homogeneity included in the prefactor. -/
theorem bandSpectralFactorialIntensity_eq_withDensity_unfoldedFlagFormula
    {W L n k m : ℕ} (h : L*W = n+1) (hkm : k+m = n+1) (hW : 0 < W) (hk : k ≤ W)
    {s : ℝ} (hs : 0 < s) (a : ℂ) :
    let d := schurFlagRingLayout h hkm
    let q := schurFlagRingPivots d hk
    bandSpectralFactorialIntensity (matrixLaw W L) k s a =
      volume.withDensity (schurFlagUnfoldedFlagDensity d q s a) := by
  intro d q
  let f := schurFlagHaarPhysicalDensity (schurFlagReindexedRingSupport d) q ((6*(W:ℝ≥0))⁻¹)
  have hf : Measurable f := measurable_schurFlagHaarPhysicalDensity _ _ _
  rw [bandSpectralFactorialIntensity_eq_map_unfolding _ hs a,
    bandSpectralFactorialIntensity_eq_withDensity_haarSchur h hkm hW hk]
  change (volume.withDensity f).map (schurFlagUnfolding k hs a) = _
  rw [map_withDensity_schurFlagUnfolding hs a hf]
  congr 1
  funext x
  exact schurFlagUnfoldedFlagDensity_eq_haar d q hW (hkm.trans h.symm) hs a x

/-- The same formula as a real-valued density of the finite factorial intensity. -/
theorem bandSpectralFactorialIntensity_eq_withDensity_ofReal_unfoldedFlagFormula
    {W L n k m : ℕ} (h : L*W = n+1) (hkm : k+m = n+1) (hW : 0 < W) (hk : k ≤ W)
    {s : ℝ} (hs : 0 < s) (a : ℂ) :
    let d := schurFlagRingLayout h hkm
    let q := schurFlagRingPivots d hk
    bandSpectralFactorialIntensity (matrixLaw W L) k s a =
      volume.withDensity (fun x ↦ ENNReal.ofReal (schurFlagUnfoldedFlagDensity d q s a x).toReal) := by
  intro d q
  let f := schurFlagUnfoldedFlagDensity d q s a
  have hf : Measurable f := measurable_schurFlagUnfoldedFlagDensity d q hW (hkm.trans h.symm) hs a
  rw [bandSpectralFactorialIntensity_eq_withDensity_unfoldedFlagFormula h hkm hW hk hs a]
  change volume.withDensity f = _
  have hFin : (∫⁻ x, f x) ≠ ⊤ := by
    have hLaw := congrArg (fun μ : Measure (Fin k → ℂ) ↦ μ Set.univ)
      (bandSpectralFactorialIntensity_eq_withDensity_unfoldedFlagFormula h hkm hW hk hs a)
    change bandSpectralFactorialIntensity (matrixLaw W L) k s a Set.univ = volume.withDensity f Set.univ at hLaw
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,bandSpectralFactorialIntensity_univ] at hLaw
    rw [← hLaw]
    exact ENNReal.natCast_ne_top _
  apply withDensity_congr_ae
  filter_upwards [ae_lt_top hf hFin] with x hx
  exact (ENNReal.ofReal_toReal hx.ne).symm

end NHBandPoisson
