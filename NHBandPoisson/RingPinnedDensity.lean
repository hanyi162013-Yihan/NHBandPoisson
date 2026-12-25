module

public import NHBandPoisson.SpectralRowDensitySymmetry

/-! Every single-row inverse-weight density agrees almost everywhere
with the per-site mean eigenvalue density of a periodic box. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators ENNReal Fin.NatCast Fin.CommRing

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem ae_ringRowInverseWeightDensity_eq (hW : 0<W) (hℓ : 4≤ℓ) (i j : Site W ℓ) (k : ℕ) :
    boxRowInverseWeightDensity Adjacent i k =ᵐ[(volume : Measure ℂ)] boxRowInverseWeightDensity Adjacent j k := by
  let : NeZero ℓ := ⟨by omega⟩
  let e : Site W ℓ ≃ Site W ℓ := (Equiv.addRight (j.1-i.1)).prodCongr (Equiv.swap i.2 j.2)
  have he : e i=j := by
    apply Prod.ext
    · change i.1+(j.1-i.1)=j.1
      abel
    · exact Equiv.swap_apply_left ..
  have hAdj (x y : Site W ℓ) : Adjacent (e x).1 (e y).1 ↔ Adjacent x.1 y.1 :=
    adjacent_rotate_iff (j.1-i.1) x.1 y.1
  have hM : MeasurePreserving (fun A : BandMatrix W ℓ ↦ A.submatrix e e) (matrixLaw W ℓ) (matrixLaw W ℓ) :=
    ⟨(continuous_id.matrix_submatrix e e).measurable,supportedBoxLaw_map_reindex (fun p ↦ Adjacent p.1.1 p.2.1) e hAdj⟩
  rw [← he]
  exact ae_boxRowInverseWeightDensity_eq_of_reindex Adjacent hW (fun _ ↦ Or.inl rfl) (matrixLaw W ℓ)
    i k e hAdj hM (ae_charpoly_separable hW) (ae_charpoly_coprime_principalMinors hW hℓ)
    (matrixLaw_eq_map_splitBoxRow W ℓ)

theorem lintegral_finiteRingDensity_mul_test_eq (hW : 0<W) (hℓ : 0<ℓ) (F : ℂ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, finiteRingDensity W ℓ z*F z) =
      (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*(∫⁻ z, F z ∂expectedSpectrum (matrixLaw W ℓ)) := by
  rw [matrixLaw_eq_map_independentTraceShift hW hℓ,
    lintegral_expectedSpectrum_scalarShift _ (traceShiftVariance_pos hW hℓ) hF]
  unfold finiteRingDensity
  simp_rw [mul_assoc]
  exact lintegral_const_mul _ ((measurable_gaussianSpectrumDensity _ _).mul hF)

theorem ae_finiteRingDensity_eq_boxMarkedInverseWeight (hW : 0<W) (hℓ : 4≤ℓ) :
    finiteRingDensity W ℓ =ᵐ[(volume : Measure ℂ)]
      boxMarkedDensity (fun p ↦ Adjacent p.1.1 p.2.1) (boxSpectralInversePowerMark (W := W) (ℓ := ℓ) Adjacent 1) := by
  let P : BoxEntrySupport W ℓ := fun p ↦ Adjacent p.1.1 p.2.1
  let H := boxSpectralInversePowerMark (W := W) (ℓ := ℓ) Adjacent 1
  have hH : Measurable H := measurable_boxSpectralInversePowerMark Adjacent 1
  have hF : Measurable (finiteRingDensity W ℓ) := (measurable_gaussianSpectrumDensity _ _).const_mul _
  have hD : Measurable (boxMarkedDensity P H) := by
    unfold boxMarkedDensity
    exact (Finset.measurable_fun_sum _ (fun i _ ↦ measurable_boxRowMarkedDensity P i hH)).const_mul _
  apply ae_eq_of_lintegral_mul_spectralTest_eq hF hD
  intro F hF
  have hℓ' : 0<ℓ := by omega
  exact (lintegral_finiteRingDensity_mul_test_eq hW hℓ' F hF).trans
    (lintegral_expectedSpectrum_inverseWeight Adjacent hW hℓ' (fun _ ↦ Or.inl rfl) (matrixLaw W ℓ)
      (ae_charpoly_separable hW) (ae_charpoly_coprime_principalMinors hW hℓ)
      (matrixLaw_eq_map_splitBoxRow W ℓ) F hF)

theorem ae_finiteRingDensity_eq_rowInverseWeight (hW : 0<W) (hℓ : 4≤ℓ) (a : Site W ℓ) :
    finiteRingDensity W ℓ =ᵐ[(volume : Measure ℂ)] boxRowInverseWeightDensity Adjacent a 1 := by
  have hEq : ∀ᵐ z : ℂ ∂volume, ∀ i : Site W ℓ,
      boxRowInverseWeightDensity Adjacent i 1 z=boxRowInverseWeightDensity Adjacent a 1 z :=
    (ae_all_iff).mpr (fun i ↦ ae_ringRowInverseWeightDensity_eq hW hℓ i a 1)
  filter_upwards [ae_finiteRingDensity_eq_boxMarkedInverseWeight hW hℓ,hEq] with z hz hEq
  rw [hz]
  let n := ((W*ℓ:ℕ):ℝ≥0∞)
  let f := boxRowInverseWeightDensity Adjacent a 1 z
  change n⁻¹*(∑ i, boxRowInverseWeightDensity Adjacent i 1 z)=f
  simp_rw [hEq,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  have hMul : (((ℓ*W:ℕ):ℝ≥0∞))=n := by rw [Nat.mul_comm]
  have hn : n≠0 := by unfold n; exact_mod_cast (Nat.mul_pos hW a.1.pos).ne'
  have hTop : n≠⊤ := ENNReal.natCast_ne_top _
  rw [hMul,← mul_assoc,mul_comm n⁻¹ n,ENNReal.mul_inv_cancel hn hTop,one_mul]

end NHBandPoisson
