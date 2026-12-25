module

public import NHBandPoisson.BoxIntervalGreenLocality
public import NHBandPoisson.BoxResolventMoments

/-! Section 7. The small moment of the interval error is available for
any entry. For an entry in the source window, the active-column bound
also gives a moment of order 3/2. This works for all lengths. -/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W ℓ r m : ℕ}

theorem expandedFarColumn_active_constant (hW : 0 < W) :
    ENNReal.ofReal ((1 + (1 - (3/4:ℝ))⁻¹) * (3 * (W : ℝ)) ^ (3/4:ℝ)) ≤
      ENNReal.ofReal (15 * (W:ℝ)^2) := by
  have hw : (1:ℝ) ≤ W := by exact_mod_cast hW
  have h := Real.rpow_le_self_of_one_le (show 1 ≤ 3 * (W:ℝ) by linarith)
    (show (3/4:ℝ) ≤ 1 by norm_num)
  apply ENNReal.ofReal_le_ofReal
  rw [show 1 + (1 - (3/4:ℝ))⁻¹ = 5 by norm_num]
  nlinarith

theorem expandedFarColumn_open_moment (hW : 0 < W) (z : ℂ) (x y : Site W ℓ)
    (hxy : OpenAdjacent y.1 x.1) :
    (∫⁻ A, scalarSquarePower (3/4) (boxGreenEntry z x y A) ∂openMatrixLaw W ℓ) ≤
      ENNReal.ofReal (15*(W:ℝ)^2) := by
  have h := lintegral_openResolventColumn_active_le hW z y {x}
    (by simpa using hxy) (by norm_num : (0:ℝ)<3/4) (by norm_num)
  refine le_trans ?_ (expandedFarColumn_active_constant hW)
  simpa only [restrictedMass,Finset.sum_singleton,scalarSquarePower,boxGreenEntry,Matrix.col_apply] using h

theorem expandedFarColumn_ring_moment (hW : 0 < W) (z : ℂ) (x y : Site W ℓ)
    (hxy : OpenAdjacent y.1 x.1) :
    (∫⁻ A, scalarSquarePower (3/4) (boxGreenEntry z x y A) ∂matrixLaw W ℓ) ≤
      ENNReal.ofReal (15*(W:ℝ)^2) := by
  have h := lintegral_ringResolventColumn_active_le hW z y {x}
    (by simpa using openAdjacent_adjacent hxy) (by norm_num : (0:ℝ)<3/4) (by norm_num)
  refine le_trans ?_ (expandedFarColumn_active_constant hW)
  simpa only [restrictedMass,Finset.sum_singleton,scalarSquarePower,boxGreenEntry,Matrix.col_apply] using h

theorem expandedFarColumn_difference_moment
    (μ : Measure (BandMatrix W ℓ)) (hW : 0<W)
    (e : Site W r ↪ Site W ℓ) (z : ℂ) (x y : Site W r)
    (hxy : OpenAdjacent y.1 x.1)
    (hMap : MeasurePreserving (fun A : BandMatrix W ℓ ↦ A.submatrix e e) μ (openMatrixLaw W r))
    (hFull : (∫⁻ A, scalarSquarePower (3/4) (boxGreenEntry z (e x) (e y) A) ∂μ)≤ENNReal.ofReal (15*(W:ℝ)^2)) :
    (∫⁻ A, scalarSquarePower (3/4) (boxIntervalGreenDifference e z x y A) ∂μ)≤ENNReal.ofReal (120*(W:ℝ)^2) := by
  let F (A : BandMatrix W ℓ) := scalarSquarePower (3/4) (boxGreenEntry z (e x) (e y) A)
  let G (A : BandMatrix W r) := scalarSquarePower (3/4) (boxGreenEntry z x y A)
  have hF : Measurable F := (measurable_scalarSquarePower (3/4)).comp (measurable_boxGreenEntry z (e x) (e y))
  have hG : Measurable G := (measurable_scalarSquarePower (3/4)).comp (measurable_boxGreenEntry z x y)
  have hSub : (∫⁻ A, G (A.submatrix e e) ∂μ)≤ENNReal.ofReal (15*(W:ℝ)^2) := by
    rw [hMap.lintegral_comp hG]
    exact expandedFarColumn_open_moment hW z x y hxy
  calc
    _ ≤ ∫⁻ A, 4*(F A+G (A.submatrix e e)) ∂μ :=
      lintegral_mono fun A ↦ scalarSquarePower_sub_threeQuarters_le _ _
    _ = 4*((∫⁻ A, F A ∂μ)+(∫⁻ A, G (A.submatrix e e) ∂μ)) := by
      have hSum : Measurable (fun A : BandMatrix W ℓ ↦ F A+G (A.submatrix e e)) :=
        hF.add (hG.comp hMap.measurable)
      rw [lintegral_const_mul 4 hSum,lintegral_add_left hF]
    _ ≤ 4*(ENNReal.ofReal (15*(W:ℝ)^2)+ENNReal.ofReal (15*(W:ℝ)^2)) :=
      mul_le_mul_right (add_le_add hFull hSub) _
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
      congr 1
      ring

theorem expandedFarColumn_interpolation
    (μ : Measure (BandMatrix W ℓ)) (hW : 0<W) (e : Site W r ↪ Site W ℓ) (z : ℂ) (x y : Site W r)
    (D : ℕ) {q C c : ℝ} (hq : 0<q) (hq' : q≤3/8) (hc : 0≤c)
    (hSmall : (∫⁻ A, scalarSquarePower (q/3) (boxIntervalGreenDifference e z x y A) ∂μ)≤
      ENNReal.ofReal (12*(max 1 C)^2*(W:ℝ)^37*Real.exp (-(c/3)*D/W)))
    (hLarge : (∫⁻ A, scalarSquarePower (3/4) (boxIntervalGreenDifference e z x y A) ∂μ)≤
      ENNReal.ofReal (120*(W:ℝ)^2)) :
    (∫⁻ A, ENNReal.ofReal ‖boxIntervalGreenDifference e z x y A‖ ∂μ)≤
      ENNReal.ofReal (1440*(max 1 C)^2*(W:ℝ)^39*Real.exp (-(c/9)*D/W)) := by
  let t := (1/2:ℝ)/(3/2-2*(q/3))
  let P := 12*(max 1 C)^2*(W:ℝ)^37
  let Q := 120*(W:ℝ)^2
  let d := -(c/3)*(D:ℝ)/W
  have hw : (1:ℝ)≤W := by exact_mod_cast hW
  have hP : 1≤P := by
    have hB : (1:ℝ)≤(max 1 C)^2 := one_le_pow₀ (le_max_left ..)
    have hPW := mul_le_mul hB (one_le_pow₀ hw : 1≤(W:ℝ)^37) zero_le_one (by positivity)
    unfold P
    nlinarith
  have hQ : 1≤Q := by
    have h := one_le_pow₀ hw (n := 2)
    unfold Q
    linarith
  have hDen : 0<(3/2:ℝ)-2*(q/3) := by linarith
  have ht : 1/3≤t := (le_div_iff₀ hDen).mpr (by linarith)
  have ht₀ : 0≤t := (by norm_num : (0:ℝ)≤1/3).trans ht
  have ht₁ : t≤1 := (div_le_one₀ hDen).mpr (by linarith)
  have hd : d≤0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (by positivity)
  have hExp : Real.exp (d*t)≤Real.exp (-(c/9)*(D:ℝ)/W) := by
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonpos_left ht hd).trans_eq (by unfold d; ring)
  have hA : (ENNReal.ofReal (P*Real.exp d))^t≤ENNReal.ofReal (P*Real.exp (-(c/9)*(D:ℝ)/W)) :=
    (ofReal_expEnvelope_rpow_le P d hP ht₀ ht₁).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hExp (zero_le_one.trans hP)))
  have hB : (ENNReal.ofReal Q)^(1-t)≤ENNReal.ofReal Q := by
    rw [ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans hQ) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_self_of_one_le hQ (by linarith))
  calc
    _ ≤ (∫⁻ A, scalarSquarePower (q/3) (boxIntervalGreenDifference e z x y A) ∂μ)^t *
        (∫⁻ A, scalarSquarePower (3/4) (boxIntervalGreenDifference e z x y A) ∂μ)^(1-t) :=
      lintegral_ofReal_norm_le_of_two_moments μ _ (measurable_boxIntervalGreenDifference e z x y)
        (by positivity) (by linarith)
    _ ≤ ENNReal.ofReal (P*Real.exp (-(c/9)*(D:ℝ)/W))*ENNReal.ofReal Q :=
      mul_le_mul' ((ENNReal.rpow_le_rpow hSmall ht₀).trans hA)
        ((ENNReal.rpow_le_rpow hLarge (by linarith)).trans hB)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold P Q
      ring

theorem expandedFarColumn_open_interval (hW : 0<W) (z : ℂ) (s : ℕ) (hr : s+r≤ℓ)
    (x y : Site W r) (D : ℕ) {q C c : ℝ} (hq : 0<q) (hq' : q≤3/8) (hC : 0<C) (hc : 0≤c)
    (hxy : OpenAdjacent y.1 x.1)
    {K : Set ℂ} (hz : z∈K) (hDecay : GaussianBoxBlockDecay W K q C c)
    (hNear : ∀ u : Site W r, ∀ v : RestrictionExterior (boxIntervalSiteEmbedding W s hr),
      OpenAdjacent (boxIntervalSiteEmbedding W s hr u).1 v.val.1 → D≤openBlockDistance x.1 u.1) :
    (∫⁻ A, ENNReal.ofReal ‖boxIntervalGreenDifference (boxIntervalSiteEmbedding W s hr) z x y A‖
      ∂openMatrixLaw W ℓ)≤ENNReal.ofReal (1440*(max 1 C)^2*(W:ℝ)^39*Real.exp (-(c/9)*D/W)) := by
  let e := boxIntervalSiteEmbedding W s hr
  have hMap : MeasurePreserving (fun A : BandMatrix W ℓ ↦ A.submatrix e e)
      (openMatrixLaw W ℓ) (openMatrixLaw W r) :=
    ⟨(continuous_id.matrix_submatrix e e).measurable,openMatrixLaw_map_boxInterval W s hr⟩
  have hFull := expandedFarColumn_open_moment hW z (e x) (e y)
    ((openAdjacent_boxInterval_iff s hr y.1 x.1).mpr hxy)
  exact expandedFarColumn_interpolation _ hW e z x y D hq hq' hc
    (lintegral_openIntervalGreenDifference_le hW z s hr x y D hq (by linarith) hC hc hz hDecay hNear)
    (expandedFarColumn_difference_moment _ hW e z x y hxy hMap hFull)

theorem expandedFarColumn_ring_interval_entry (hW : 0<W) (z : ℂ) (s : ℕ)
    (hr : s+r≤m+3) (hr' : r<m+3) (x y : Site W r) (D : ℕ)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤3/8) (hC : 0<C) (hc : 0≤c)
    (hxy : OpenAdjacent y.1 x.1)
    {K : Set ℂ} (hz : z∈K) (hDecay : GaussianBoxBlockDecay W K q C c)
    (hNear : ∀ u : Site W r, ∀ v : RestrictionExterior (boxIntervalSiteEmbedding W s hr),
      Adjacent (boxIntervalSiteEmbedding W s hr u).1 v.val.1 → D≤openBlockDistance x.1 u.1) :
    (∫⁻ A, ENNReal.ofReal ‖boxIntervalGreenDifference (boxIntervalSiteEmbedding W s hr) z x y A‖
      ∂matrixLaw W (m+3))≤ENNReal.ofReal (1440*(max 1 C)^2*(W:ℝ)^39*Real.exp (-(c/9)*D/W)) := by
  let e := boxIntervalSiteEmbedding W s hr
  have hMap : MeasurePreserving (fun A : BandMatrix W (m+3) ↦ A.submatrix e e)
      (matrixLaw W (m+3)) (openMatrixLaw W r) :=
    ⟨(continuous_id.matrix_submatrix e e).measurable,matrixLaw_map_boxInterval W s hr hr'⟩
  have hFull := expandedFarColumn_ring_moment hW z (e x) (e y)
    ((openAdjacent_boxInterval_iff s hr y.1 x.1).mpr hxy)
  exact expandedFarColumn_interpolation _ hW e z x y D hq hq' hc
    (lintegral_ringIntervalGreenDifference_le hW z s hr hr' x y D hq (by linarith) hC hc hz hDecay hNear)
    (expandedFarColumn_difference_moment _ hW e z x y hxy hMap hFull)

end NHBandPoisson
