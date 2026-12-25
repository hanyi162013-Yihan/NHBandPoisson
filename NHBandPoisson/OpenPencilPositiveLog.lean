module

public import NHBandPoisson.BoxInverseFrobeniusMoment
public import NHBandPoisson.ResolventPencilPositiveMoment
public import NHBandPoisson.PositiveLogFractionalMoment
public import NHBandPoisson.UniformBlockSpatialDecay
public import NHBandPoisson.RowMassRadialTail

/-! The positive logarithm of the derivative of the resampled row
quotient has a logarithmic bound in the size of an ordinary path. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal NNReal BigOperators Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- Polynomial fractional resolvent moments are sufficient for the
Jensen argument for the companion count. -/
theorem exists_openResolventSquareMassPower_poly {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ p : ℝ, 0<p ∧ p≤1 ∧ ∃ C≥1, ∀ W ℓ : ℕ, 0<W → ∀ z∈bulk δ,
      (∫⁻ A, squareMassPower p (shiftedBandMatrix A z)⁻¹ ∂openMatrixLaw W ℓ)≤
        ENNReal.ofReal (C*((W*ℓ:ℕ):ℝ)^17) := by
  obtain ⟨p,hp,hp',C,hC,c,hc,hDecay⟩ := exists_gaussianBoxBlockDecay_allWidths hδ hδ'
  refine ⟨p,hp,by linarith,max 1 C,le_max_left ..,?_⟩
  intro W ℓ hW z hz
  let μ := openMatrixLaw W ℓ
  have hEach (a b : Fin ℓ) : boxResolventBlockMoment μ a b z p≤ENNReal.ofReal (C*(W:ℝ)^17) := by
    refine ((hDecay W hW).1 z hz ℓ a b).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
  refine (lintegral_boxResolventSquareMassPower_le_sum μ z hp (by linarith)).trans ?_
  calc
    _ ≤ ∑ _ : Fin ℓ, ∑ _ : Fin ℓ, ENNReal.ofReal (C*(W:ℝ)^17) :=
      Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hEach a b
    _ = ENNReal.ofReal ((ℓ:ℝ)^2*C*(W:ℝ)^17) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← ENNReal.ofReal_natCast ℓ,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg ℓ)]
      congr 1
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
      · simp
      have hl : (1:ℝ)≤ℓ := by exact_mod_cast hℓ
      rw [Nat.cast_mul,mul_pow]
      calc
        _ = C*(W:ℝ)^17*(ℓ:ℝ)^2 := by ring
        _ ≤ (max 1 C)*(W:ℝ)^17*(ℓ:ℝ)^17 := by
          gcongr
          · exact le_max_right _ _
          · decide
        _ = _ := by ring

noncomputable def rowResolventDerivativeValue (A : BandMatrix W ℓ)
    (i : Site W ℓ) (y : BandVector W ℓ) (z : ℂ) : ℂ :=
  let G := (shiftedBandMatrix A z)⁻¹
  (y ᵥ*(G*G)) i

theorem measurable_embeddedGaussianRow {J : Type*} [Fintype J] (e : J ↪ Site W ℓ) :
    Measurable (embeddedGaussianRow e) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases hj : j∈Set.range e
  · obtain ⟨k,rfl⟩ := hj
    simpa only [embeddedGaussianRow_apply_of_mem] using (measurable_pi_apply k : Measurable (fun y : J → ℂ ↦ y k))
  · simp only [embeddedGaussianRow_apply_of_notMem e _ hj]
    exact measurable_const

theorem measurable_rowResolventDerivativeValue_joint (i : Site W ℓ) :
    Measurable (fun p : (BandMatrix W ℓ × BandVector W ℓ) × ℂ ↦
      rowResolventDerivativeValue p.1.1 i p.1.2 p.2) := by
  let X := (BandMatrix W ℓ × BandVector W ℓ) × ℂ
  let G (p : X) := (shiftedBandMatrix p.1.1 p.2)⁻¹
  have hS : Continuous (fun p : X ↦ shiftedBandMatrix p.1.1 p.2) :=
    (continuous_fst.comp continuous_fst).sub (continuous_snd.smul continuous_const)
  have hG : Measurable G := measurable_complexMatrixInverse.comp hS.measurable
  have hB : Measurable (fun p : X ↦ p.1.2) := measurable_snd.comp measurable_fst
  unfold rowResolventDerivativeValue Matrix.vecMul dotProduct
  change Measurable (fun p : X ↦ ∑ j, p.1.2 j*(G p*G p) j i)
  exact Finset.measurable_fun_sum _ fun j _ ↦ ((measurable_pi_apply j).comp hB).mul
    ((measurable_matrixMul_complex hG hG).eval_matrix (i := j) (j := i))

theorem measurable_rowResolventDerivativeValue {J : Type*} [Fintype J]
    (i : Site W ℓ) (e : J ↪ Site W ℓ) (z : ℂ) :
    Measurable (fun p : BandMatrix W ℓ × (J → ℂ) ↦
      rowResolventDerivativeValue p.1 i (embeddedGaussianRow e p.2) z) := by
  let X := BandMatrix W ℓ × (J → ℂ)
  let P (p : X) := ((p.1,embeddedGaussianRow e p.2),z)
  have hP : Measurable P := (measurable_fst.prodMk
    ((measurable_embeddedGaussianRow e).comp measurable_snd)).prodMk measurable_const
  exact (measurable_rowResolventDerivativeValue_joint i).comp hP

set_option maxHeartbeats 1400000 in
theorem exists_openRowResolventDerivative_positiveLog_le {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ K>0, ∀ W ℓ : ℕ, 0<W → ∀ z∈bulk δ, ∀ (i : Site W ℓ) (J : Type) [Fintype J]
      (e : J ↪ Site W ℓ),
      (∫⁻ A, ∫⁻ y, ENNReal.ofReal (Real.log
        ‖deriv (rowResolventQuotient A i (embeddedGaussianRow e y)) z‖)
        ∂Measure.pi (fun _ : J ↦ entryLaw W) ∂openMatrixLaw W ℓ) ≤
        ENNReal.ofReal (K*Real.log (2*((W*ℓ:ℕ):ℝ))) := by
  obtain ⟨p,hp,hp',C,hC,hMom⟩ := exists_openResolventSquareMassPower_poly hδ hδ'
  let K := (18+(Real.log C+1)/Real.log 2)/p
  have hK : 0<K := div_pos (by positivity [Real.log_nonneg hC, Real.log_pos (by norm_num : (1:ℝ)<2)]) hp
  refine ⟨K,hK,?_⟩
  intro W ℓ hW z hz i J _ e
  let m : ℝ := ((W*ℓ:ℕ):ℝ)
  let μ := openMatrixLaw W ℓ
  let σ : ℝ≥0 := (6*(W:ℝ≥0))⁻¹
  let ν := Measure.pi (fun _ : J ↦ circularGaussian σ)
  let t (x : BandMatrix W ℓ × (J → ℂ)) :=
    ‖rowResolventDerivativeValue x.1 i (embeddedGaussianRow e x.2) z‖
  let D : ℝ := C*(2*m)^18
  have hm : 1≤m := by
    change (1:ℝ)≤((W*ℓ:ℕ):ℝ)
    exact_mod_cast Nat.succ_le_iff.mpr (Nat.mul_pos hW (Nat.zero_lt_of_lt i.1.isLt))
  have hw : (1:ℝ)≤W := by exact_mod_cast hW
  have hD : 1≤D := by
    have h₂ : (1:ℝ)≤(2*m)^18 := one_le_pow₀ (by linarith)
    simpa only [one_mul] using mul_le_mul hC h₂ zero_le_one (zero_le_one.trans hC)
  have ht : Measurable t := (measurable_rowResolventDerivativeValue i e z).norm
  have hDet := ae_open_shiftedBandMatrix_det_ne_zero hW (ℓ := ℓ) z
  have hCard : (Fintype.card J:ℝ)≤m := by
    have hJ := Fintype.card_le_of_embedding e
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hJ
    change (Fintype.card J:ℝ)≤((W*ℓ:ℕ):ℝ)
    rw [Nat.mul_comm]
    exact_mod_cast hJ
  have hσ : 2*(σ:ℝ)≤1 := by
    simp only [σ,NNReal.coe_inv,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_natCast]
    rw [← div_eq_mul_inv]
    exact (div_le_one₀ (by positivity)).mpr (by linarith)
  have hcσ : 1+(Fintype.card J:ℝ)*(2*(σ:ℝ))≤2*m := by
    have hL : (Fintype.card J:ℝ)*(2*(σ:ℝ))≤m := (mul_le_of_le_one_right (Nat.cast_nonneg _) hσ).trans hCard
    linarith
  have hFrac : (∫⁻ x, ENNReal.ofReal ((t x)^p) ∂μ.prod ν) ≤ ENNReal.ofReal D := by
    have hT : Measurable (fun x ↦ ENNReal.ofReal ((t x)^p)) :=
      ENNReal.measurable_ofReal.comp ((measurable_realRpow_const p).comp ht)
    rw [lintegral_prod _ hT.aemeasurable]
    have he : (∫⁻ A, ∫⁻ y, ENNReal.ofReal ((t (A,y))^p) ∂ν ∂μ) =
        ∫⁻ A, ∫⁻ y, ENNReal.ofReal (‖deriv (rowResolventQuotient A i (embeddedGaussianRow e y)) z‖^p) ∂ν ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hDet] with A hA
      apply lintegral_congr
      intro y
      rw [(hasDerivAt_rowResolventQuotient i (embeddedGaussianRow e y) hA).deriv]
      rfl
    rw [he]
    refine (lintegral_resolventPencil_deriv_positivePower_le μ σ z hDet i e hp (by linarith)).trans ?_
    have hBound := mul_le_mul' (ENNReal.ofReal_le_ofReal hcσ) (hMom W ℓ hW z hz)
    refine hBound.trans ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0≤2*m)]
    apply ENNReal.ofReal_le_ofReal
    change 2*m*(C*m^17)≤C*(2*m)^18
    rw [show (18:ℕ)=17+1 by decide,pow_succ]
    calc
      _ = C*(m^17)*(2*m) := by ring
      _ ≤ C*(2*m)^17*(2*m) := by gcongr; linarith
      _ = _ := by ring
  have hLog := lintegral_positiveLog_le_of_fractionalMoment (μ.prod ν) ht
    (fun x ↦ norm_nonneg _) hp hD hFrac
  have hL : Measurable (fun x ↦ ENNReal.ofReal (Real.log (t x))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_log.comp ht)
  rw [lintegral_prod _ hL.aemeasurable] at hLog
  have he : (∫⁻ A, ∫⁻ y, ENNReal.ofReal (Real.log (t (A,y))) ∂ν ∂μ) =
      ∫⁻ A, ∫⁻ y, ENNReal.ofReal (Real.log
        ‖deriv (rowResolventQuotient A i (embeddedGaussianRow e y)) z‖) ∂ν ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hDet] with A hA
    apply lintegral_congr
    intro y
    rw [(hasDerivAt_rowResolventQuotient i (embeddedGaussianRow e y) hA).deriv]
    rfl
  change (∫⁻ A, ∫⁻ y, ENNReal.ofReal (Real.log
    ‖deriv (rowResolventQuotient A i (embeddedGaussianRow e y)) z‖) ∂ν ∂μ) ≤ _
  rw [← he]
  refine hLog.trans (ENNReal.ofReal_le_ofReal ?_)
  have hl : Real.log 2≤Real.log (2*m) := Real.log_le_log (by norm_num) (by linarith)
  have hl₀ : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hLogD : Real.log D=Real.log C+18*Real.log (2*m) := by
    unfold D
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
    norm_num
  rw [hLogD]
  calc
    _ = (18*Real.log (2*m)+(Real.log C+1))/p := by ring
    _ ≤ (18*Real.log (2*m)+((Real.log C+1)/Real.log 2)*Real.log (2*m))/p := by
      have h₀ : 0≤(Real.log C+1)/Real.log 2 := by positivity [Real.log_nonneg hC]
      have hh := mul_le_mul_of_nonneg_left hl h₀
      rw [div_mul_cancel₀ _ hl₀.ne'] at hh
      gcongr
    _ = _ := by unfold K; ring

end NHBandPoisson
