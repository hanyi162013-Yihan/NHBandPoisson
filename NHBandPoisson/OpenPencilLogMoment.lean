module

public import NHBandPoisson.OpenPencilPositiveLog
public import NHBandPoisson.OpenPinnedResidualLog
public import NHBandPoisson.ResolventPencilLogBound

/-! The full logarithmic derivative moment for the Gaussian path and
an independent sample of the selected row. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal NNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

abbrev OpenRowColumns (i : Site W ℓ) :=
  BoxRowColumns (fun p ↦ OpenAdjacent p.1.1 p.2.1) i

private theorem lintegral_openRow_split {F : BandMatrix W ℓ → ℝ≥0∞}
    (hF : Measurable F) (i : Site W ℓ) :
    let P : BoxEntrySupport W ℓ := fun p ↦ OpenAdjacent p.1.1 p.2.1
    (∫⁻ A, F A ∂openMatrixLaw W ℓ) =
      ∫⁻ x, ∫⁻ y, F (assembleSplitBoxRow P i (x,y))
        ∂Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W)
        ∂Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W) := by
  intro P
  have hM := (continuous_assembleSplitBoxRow P i).measurable
  have hG : Measurable (fun x ↦ F (assembleSplitBoxRow P i x)) := hF.comp hM
  rw [openMatrixLaw_eq_map_splitBoxRow W ℓ i,lintegral_map hF hM,lintegral_prod _ hG.aemeasurable]

set_option maxHeartbeats 1500000 in
private theorem lintegral_openRowResolventDerivative_negativeLog_le
    (hW : 0<W) (z : ℂ) (i : Site W ℓ) :
    let σ : ℝ≥0 := (6*(W:ℝ≥0))⁻¹
    let e : OpenRowColumns i ↪ Site W ℓ := Function.Embedding.subtype _
    let ν := Measure.pi (fun _ : OpenRowColumns i ↦ entryLaw W)
    (∫⁻ A, ∫⁻ y, negativeLogNorm
      (deriv (rowResolventQuotient A i (embeddedGaussianRow e y)) z) ∂ν ∂openMatrixLaw W ℓ) ≤
        8+negativeLogNorm (Real.sqrt (2*(σ:ℝ)):ℂ)+
          2*∫⁻ A, ENNReal.ofReal (Real.log ‖pinnedRowResidual A z i‖) ∂openMatrixLaw W ℓ := by
  intro σ e ν
  let μ := openMatrixLaw W ℓ
  let P : BoxEntrySupport W ℓ := fun p ↦ OpenAdjacent p.1.1 p.2.1
  let π := Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)
  let E := assembleBoxRowExterior P i
  let B := assembleSplitBoxRow P i
  let F (A : BandMatrix W ℓ) (y : OpenRowColumns i → ℂ) :=
    negativeLogNorm (rowResolventDerivativeValue A i (embeddedGaussianRow e y) z)
  let G (A : BandMatrix W ℓ) := ENNReal.ofReal (Real.log ‖pinnedRowResidual A z i‖)
  let a := (8:ℝ≥0∞)+negativeLogNorm (Real.sqrt (2*(σ:ℝ)):ℂ)
  have hσ : 0<σ := by dsimp [σ]; positivity
  have hF : Measurable (fun p : BandMatrix W ℓ × (OpenRowColumns i → ℂ) ↦ F p.1 p.2) :=
    measurable_negativeLogNorm.comp (measurable_rowResolventDerivativeValue i e z)
  have hA : Measurable (fun A ↦ ∫⁻ y, F A y ∂ν) := hF.lintegral_prod_right
  have hG : Measurable G := ENNReal.measurable_ofReal.comp
    (Real.measurable_log.comp (measurable_pinnedRowResidual z i).norm)
  have hR (x : BoxRowExterior P i → ℂ) (u : OpenRowColumns i → ℂ) :
      pinnedRowResidual (B (x,u)) z i =
        gaussianRowAction (pinnedPencilCoefficients (E x) i e z) u-z := by
    have hZero (j : Site W ℓ) : E x i j=0 := by simp [E,assembleBoxRowExterior]
    have hRes : pinnedRowResidual (E x) z i = -z := by
      rw [pinnedRowResidual_eq_action_sub]
      simp [Matrix.mulVec,dotProduct,hZero]
    change pinnedRowResidual (addGaussianRow (E x) i e u) z i = _
    rw [pinnedRowResidual_addGaussianRow,hRes,← sub_eq_add_neg]
    rfl
  have hEe : ∀ᵐ x ∂π, (principalMinor (shiftedBandMatrix (E x) z) i).det≠0 := by
    apply ae_boxRowExterior_minor_ne_zero P z i
    rw [← openMatrixLaw_eq_map_splitBoxRow]
    exact ae_openShiftedPrincipalMinor_ne_zero hW z i
  have hAeq : (∫⁻ A, ∫⁻ y, negativeLogNorm
      (deriv (rowResolventQuotient A i (embeddedGaussianRow e y)) z) ∂ν ∂μ) =
        ∫⁻ A, ∫⁻ y, F A y ∂ν ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [ae_open_shiftedBandMatrix_det_ne_zero hW (ℓ := ℓ) z] with A hD
    apply lintegral_congr
    intro y
    rw [(hasDerivAt_rowResolventQuotient i (embeddedGaussianRow e y) hD).deriv]
    rfl
  rw [hAeq,lintegral_openRow_split hA i]
  change (∫⁻ x, ∫⁻ u, ∫⁻ y, F (B (x,u)) y ∂ν ∂ν ∂π)≤a+2*∫⁻ A, G A ∂μ
  have hGB : Measurable (fun x ↦ G (B x)) := hG.comp (continuous_assembleSplitBoxRow P i).measurable
  have hM : Measurable (fun x ↦ ∫⁻ u, G (B (x,u)) ∂ν) := hGB.lintegral_prod_right
  have hLift : (∫⁻ x, a+2*∫⁻ u, G (B (x,u)) ∂ν ∂π) = a+2*∫⁻ A, G A ∂μ := by
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,lintegral_const_mul _ hM,
      lintegral_openRow_split hG i]
  rw [← hLift]
  apply lintegral_mono_ae
  filter_upwards [hEe] with x hx
  let j : OpenRowColumns i := ⟨i,Or.inl rfl⟩
  have hj : e j=i := rfl
  have hν : ν = Measure.pi (fun _ : OpenRowColumns i ↦ circularGaussian σ) := by
    simp only [ν,σ,entryLaw_eq_circularGaussian]
  have hX : ∀ j, E x i j=0 := by intro j; simp [E,assembleBoxRowExterior]
  have hDet : ∀ᵐ u ∂ν, (shiftedBandMatrix (B (x,u)) z).det≠0 := by
    rw [hν]
    filter_upwards [ae_pinnedRowResidual_addGaussianRow_ne_zero (E x) z i e ⟨j,hj⟩ hσ]
      with u hu
    have hD : (principalMinor (shiftedBandMatrix (B (x,u)) z) i).det≠0 := by
      simpa only [B,assembleSplitBoxRow,shiftedPrincipalMinor_addGaussianRow] using hx
    rw [det_shiftedBandMatrix_eq_residual_mul_minor _ _ _ hD]
    exact mul_ne_zero hu hD
  have he : (∫⁻ u, ∫⁻ y, F (B (x,u)) y ∂ν ∂ν) =
      ∫⁻ u, ∫⁻ y, negativeLogNorm
        (deriv (rowResolventQuotient (B (x,u)) i (embeddedGaussianRow e y)) z) ∂ν ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [hDet] with u hu
    apply lintegral_congr
    intro y
    rw [(hasDerivAt_rowResolventQuotient i (embeddedGaussianRow e y) hu).deriv]
    rfl
  rw [he]
  simp_rw [G,hR,hν]
  exact lintegral_negativeLogNorm_resolventPencil_deriv_le hσ (E x) i e j hj z hX hx

private theorem negativeLogNorm_openRow_scale_le (hW : 0<W) (i : Site W ℓ) :
    let σ : ℝ≥0 := (6*(W:ℝ≥0))⁻¹
    negativeLogNorm (Real.sqrt (2*(σ:ℝ)):ℂ) ≤ ENNReal.ofReal (Real.log (2*((W*ℓ:ℕ):ℝ))) := by
  intro σ
  let m : ℝ := ((W*ℓ:ℕ):ℝ)
  have hW₀ : 0<(W:ℝ) := by positivity
  have hmW : (W:ℝ)≤m := by
    change (W:ℝ)≤((W*ℓ:ℕ):ℝ)
    exact_mod_cast Nat.le_mul_of_pos_right W (Nat.zero_lt_of_lt i.1.isLt)
  have hm : 1≤m := (show (1:ℝ)≤W by exact_mod_cast hW).trans hmW
  have he : 2*(σ:ℝ)=1/(3*(W:ℝ)) := by
    simp only [σ,NNReal.coe_inv,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_natCast]
    field_simp
    norm_num
  unfold negativeLogNorm
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),he,Real.log_sqrt (by positivity),
    Real.log_div (by norm_num) (by positivity),Real.log_one,zero_sub]
  apply ENNReal.ofReal_le_ofReal
  have hCalc : 3*(W:ℝ)≤(2*m)^2 := by nlinarith
  have hLog := Real.log_le_log (show 0<3*(W:ℝ) by positivity) hCalc
  rw [Real.log_pow] at hLog
  norm_num at hLog
  linarith

set_option maxHeartbeats 1700000 in
/-- The expected absolute logarithm in the analytic comparison of
Lemma 5.2 has the required order log(2m). -/
theorem exists_openRowResolventDerivative_absLog_le {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ K>0, ∀ W ℓ : ℕ, 0<W → ∀ z∈bulk δ, ∀ i : Site W ℓ,
      let e : OpenRowColumns i ↪ Site W ℓ := Function.Embedding.subtype _
      (∫⁻ A, ∫⁻ y, ENNReal.ofReal |Real.log
        ‖deriv (rowResolventQuotient A i (embeddedGaussianRow e y)) z‖|
        ∂Measure.pi (fun _ : OpenRowColumns i ↦ entryLaw W) ∂openMatrixLaw W ℓ) ≤
        ENNReal.ofReal (K*Real.log (2*((W*ℓ:ℕ):ℝ))) := by
  obtain ⟨A,hA,hPos⟩ := exists_openRowResolventDerivative_positiveLog_le hδ hδ'
  obtain ⟨B,hB,hRes⟩ := exists_openPinnedRowResidual_positiveLog_le hδ hδ'
  let K := A+8/Real.log 2+1+2*B
  have hlog₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨K,by unfold K; positivity,?_⟩
  intro W ℓ hW z hz i e
  let μ := openMatrixLaw W ℓ
  let ν := Measure.pi (fun _ : OpenRowColumns i ↦ entryLaw W)
  let m : ℝ := ((W*ℓ:ℕ):ℝ)
  let Z (X : BandMatrix W ℓ) (y : OpenRowColumns i → ℂ) :=
    rowResolventDerivativeValue X i (embeddedGaussianRow e y) z
  let T (X : BandMatrix W ℓ) (y : OpenRowColumns i → ℂ) :=
    deriv (rowResolventQuotient X i (embeddedGaussianRow e y)) z
  let F (X : BandMatrix W ℓ) (y : OpenRowColumns i → ℂ) := ENNReal.ofReal (Real.log ‖Z X y‖)
  let G (X : BandMatrix W ℓ) (y : OpenRowColumns i → ℂ) := negativeLogNorm (Z X y)
  have hZ : Measurable (fun p : BandMatrix W ℓ × (OpenRowColumns i → ℂ) ↦ Z p.1 p.2) :=
    measurable_rowResolventDerivativeValue i e z
  have hf : Measurable (fun p : BandMatrix W ℓ × (OpenRowColumns i → ℂ) ↦ F p.1 p.2) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_log.comp hZ.norm)
  have hF : Measurable (fun X ↦ ∫⁻ y, F X y ∂ν) := hf.lintegral_prod_right
  have hDet := ae_open_shiftedBandMatrix_det_ne_zero hW (ℓ := ℓ) z
  have hEq {H : ℂ → ℝ≥0∞} : (∫⁻ X, ∫⁻ y, H (Z X y) ∂ν ∂μ) =
      ∫⁻ X, ∫⁻ y, H (T X y) ∂ν ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hDet] with X hX
    apply lintegral_congr
    intro y
    rw [show T X y=Z X y from (hasDerivAt_rowResolventQuotient i (embeddedGaussianRow e y) hX).deriv]
  have hAbs (u : ℂ) : ENNReal.ofReal |Real.log ‖u‖| =
      ENNReal.ofReal (Real.log ‖u‖)+negativeLogNorm u := by
    by_cases hu : 0≤Real.log ‖u‖
    · rw [abs_of_nonneg hu,negativeLogNorm,ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hu),add_zero]
    · rw [abs_of_nonpos (le_of_not_ge hu),negativeLogNorm,ENNReal.ofReal_of_nonpos (le_of_not_ge hu),zero_add]
  change (∫⁻ X, ∫⁻ y, ENNReal.ofReal |Real.log ‖T X y‖| ∂ν ∂μ)≤_
  rw [← hEq (H := fun u ↦ ENNReal.ofReal |Real.log ‖u‖|)]
  simp_rw [hAbs]
  change (∫⁻ X, ∫⁻ y, F X y+G X y ∂ν ∂μ)≤_
  have hSum (X : BandMatrix W ℓ) : (∫⁻ y, F X y+G X y ∂ν) =
      (∫⁻ y, F X y ∂ν)+∫⁻ y, G X y ∂ν :=
    lintegral_add_left (hf.comp (measurable_const.prodMk measurable_id)) _
  simp_rw [hSum]
  rw [lintegral_add_left hF,hEq (H := fun u ↦ ENNReal.ofReal (Real.log ‖u‖)),
    hEq (H := negativeLogNorm)]
  have hm : 1≤m := by
    change (1:ℝ)≤((W*ℓ:ℕ):ℝ)
    exact_mod_cast Nat.succ_le_iff.mpr (Nat.mul_pos hW (Nat.zero_lt_of_lt i.1.isLt))
  have hlog : Real.log 2≤Real.log (2*m) := Real.log_le_log (by norm_num) (by linarith)
  have hConst : (8:ℝ≥0∞)≤ENNReal.ofReal ((8/Real.log 2)*Real.log (2*m)) := by
    rw [← ENNReal.ofReal_ofNat]
    apply ENNReal.ofReal_le_ofReal
    nth_rw 1 [show (8:ℝ)=(8/Real.log 2)*Real.log 2 by field_simp]
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  have hScale := negativeLogNorm_openRow_scale_le hW i
  calc
    _ ≤ ENNReal.ofReal (A*Real.log (2*m))+
        (8+negativeLogNorm (Real.sqrt (2*((((6*(W:ℝ≥0))⁻¹):ℝ≥0):ℝ)):ℂ)+
          2*ENNReal.ofReal (B*Real.log (2*m))) := by
      apply add_le_add (hPos W ℓ hW z hz i _ e)
      exact (lintegral_openRowResolventDerivative_negativeLog_le hW z i).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hRes W ℓ hW z hz i) zero_le))
    _ ≤ ENNReal.ofReal (A*Real.log (2*m))+
        (ENNReal.ofReal ((8/Real.log 2)*Real.log (2*m))+ENNReal.ofReal (Real.log (2*m))+
          2*ENNReal.ofReal (B*Real.log (2*m))) :=
      add_le_add le_rfl (add_le_add (add_le_add hConst hScale) le_rfl)
    _ = _ := by
      have hLog : 0≤Real.log (2*m) := hlog₂.le.trans hlog
      rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
        ← ENNReal.ofReal_add (by positivity) hLog,← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      change _ = K*Real.log (2*m)
      unfold K
      ring

end NHBandPoisson
