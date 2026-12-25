module

public import NHBandPoisson.BoxIntervalGreenMoment
public import NHBandPoisson.ResolventDifferenceInterpolation

/-! The comparison of diagonal Green entries across an actual Gaussian
cut, including the first moment needed for the argument principle. -/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W ℓ r m : ℕ}

theorem lintegral_openIntervalGreenDifference_le (hW : 0<W) (z : ℂ) (s : ℕ) (hr : s+r≤ℓ)
    (x y : Site W r) (D : ℕ) {q C c : ℝ} (hq : 0<q) (hq' : q≤1) (hC : 0<C) (hc : 0≤c)
    {K : Set ℂ} (hz : z∈K) (hDecay : GaussianBoxBlockDecay W K q C c)
    (hNear : ∀ u : Site W r, ∀ v : RestrictionExterior (boxIntervalSiteEmbedding W s hr),
      OpenAdjacent (boxIntervalSiteEmbedding W s hr u).1 v.val.1 → D≤openBlockDistance x.1 u.1) :
    (∫⁻ A, scalarSquarePower (q/3) (boxIntervalGreenDifference (boxIntervalSiteEmbedding W s hr) z x y A)
      ∂openMatrixLaw W ℓ)≤ENNReal.ofReal (12*(max 1 C)^2*(W:ℝ)^37*Real.exp (-(c/3)*D/W)) := by
  let e := boxIntervalSiteEmbedding W s hr
  have hMap : MeasurePreserving (fun A : BandMatrix W ℓ ↦ A.submatrix e e)
      (openMatrixLaw W ℓ) (openMatrixLaw W r) :=
    ⟨(continuous_id.matrix_submatrix e e).measurable,openMatrixLaw_map_boxInterval W s hr⟩
  have hDet : ∀ᵐ A ∂openMatrixLaw W ℓ, (shiftedBandMatrix A z).det≠0 ∧ ((shiftedBandMatrix A z).submatrix e e).det≠0 := by
    filter_upwards [ae_open_det_shift_submatrix_ne_zero hW (Function.Embedding.refl (Site W ℓ)) z,
      ae_open_det_shift_submatrix_ne_zero hW e z] with A h1 h2
    exact ⟨h1,by rw [submatrix_shiftedBandMatrix]; exact h2⟩
  exact lintegral_boxIntervalGreenDifference_le OpenAdjacent hW z e x y D hNear
    (card_restrictionCrossingPairs_le OpenAdjacent e (openAdjacent_intervalExterior_boundary s hr)
      card_open_minorBlockNeighbors_le_two) hq hq' hC hc hMap (ae_openMatrixLaw_supported W ℓ) hDet
    (hDecay.1 z hz r) (fun b d ↦ (hDecay.1 z hz ℓ b d).trans (blockMomentEnvelope_le_prefactor hC.le hc))

theorem lintegral_ringIntervalGreenDifference_le (hW : 0<W) (z : ℂ) (s : ℕ)
    (hr : s+r≤m+3) (hr' : r<m+3)
    (x y : Site W r) (D : ℕ) {q C c : ℝ} (hq : 0<q) (hq' : q≤1) (hC : 0<C) (hc : 0≤c)
    {K : Set ℂ} (hz : z∈K) (hDecay : GaussianBoxBlockDecay W K q C c)
    (hNear : ∀ u : Site W r, ∀ v : RestrictionExterior (boxIntervalSiteEmbedding W s hr),
      Adjacent (boxIntervalSiteEmbedding W s hr u).1 v.val.1 → D≤openBlockDistance x.1 u.1) :
    (∫⁻ A, scalarSquarePower (q/3) (boxIntervalGreenDifference (boxIntervalSiteEmbedding W s hr) z x y A)
      ∂matrixLaw W (m+3))≤ENNReal.ofReal (12*(max 1 C)^2*(W:ℝ)^37*Real.exp (-(c/3)*D/W)) := by
  let e := boxIntervalSiteEmbedding W s hr
  have hMap : MeasurePreserving (fun A : BandMatrix W (m+3) ↦ A.submatrix e e)
      (matrixLaw W (m+3)) (openMatrixLaw W r) :=
    ⟨(continuous_id.matrix_submatrix e e).measurable,matrixLaw_map_boxInterval W s hr hr'⟩
  have hDet : ∀ᵐ A ∂matrixLaw W (m+3), (shiftedBandMatrix A z).det≠0 ∧ ((shiftedBandMatrix A z).submatrix e e).det≠0 := by
    filter_upwards [ae_ring_det_shift_submatrix_ne_zero hW (Function.Embedding.refl (Site W (m+3))) z,
      ae_ring_det_shift_submatrix_ne_zero hW e z] with A h1 h2
    exact ⟨h1,by rw [submatrix_shiftedBandMatrix]; exact h2⟩
  exact lintegral_boxIntervalGreenDifference_le Adjacent hW z e x y D hNear
    (card_restrictionCrossingPairs_le Adjacent e (adjacent_intervalExterior_boundary s hr)
      card_ring_minorBlockNeighbors_le_two) hq hq' hC hc hMap (ae_ringMatrixLaw_supported W (m+3)) hDet
    (hDecay.1 z hz r) (fun b d ↦ (hDecay.2 z hz m b d).trans (blockMomentEnvelope_le_prefactor hC.le hc))

theorem lintegral_boxIntervalGreenDifference_threeQuarters_le
    (μ : Measure (BandMatrix W ℓ)) (hW : 0<W)
    (e : Site W r ↪ Site W ℓ) (z : ℂ) (x : Site W r)
    (hMap : MeasurePreserving (fun A : BandMatrix W ℓ ↦ A.submatrix e e) μ (openMatrixLaw W r))
    (hFull : (∫⁻ A, scalarSquarePower (3/4) (boxGreenEntry z (e x) (e x) A) ∂μ)≤ENNReal.ofReal (15*(W:ℝ)^2)) :
    (∫⁻ A, scalarSquarePower (3/4) (boxIntervalGreenDifference e z x x A) ∂μ)≤ENNReal.ofReal (120*(W:ℝ)^2) := by
  let F (A : BandMatrix W ℓ) := scalarSquarePower (3/4) (boxGreenEntry z (e x) (e x) A)
  let G (A : BandMatrix W r) := scalarSquarePower (3/4) (boxGreenEntry z x x A)
  have hF : Measurable F := (measurable_scalarSquarePower (3/4)).comp (measurable_boxGreenEntry z (e x) (e x))
  have hG : Measurable G := (measurable_scalarSquarePower (3/4)).comp (measurable_boxGreenEntry z x x)
  have hSub : (∫⁻ A, G (A.submatrix e e) ∂μ)≤ENNReal.ofReal (15*(W:ℝ)^2) := by
    rw [hMap.lintegral_comp hG]
    exact (lintegral_boxGreenEntry_le_blockMoment _ z x x (by norm_num : (0:ℝ)≤3/4)).trans
      ((openBoxResolventBlockMoment_diag_le hW x.1 z (by norm_num) (by norm_num)).trans
        (gaussianDiagonalInverseBound_threeQuarters_le hW))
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

theorem lintegral_boxIntervalGreenDifference_norm_le
    (μ : Measure (BandMatrix W ℓ)) (hW : 0<W) (e : Site W r ↪ Site W ℓ) (z : ℂ) (x : Site W r)
    (D : ℕ) {q C c : ℝ} (hq : 0<q) (hq' : q≤3/8) (hc : 0≤c)
    (hSmall : (∫⁻ A, scalarSquarePower (q/3) (boxIntervalGreenDifference e z x x A) ∂μ)≤
      ENNReal.ofReal (12*(max 1 C)^2*(W:ℝ)^37*Real.exp (-(c/3)*D/W)))
    (hLarge : (∫⁻ A, scalarSquarePower (3/4) (boxIntervalGreenDifference e z x x A) ∂μ)≤
      ENNReal.ofReal (120*(W:ℝ)^2)) :
    (∫⁻ A, ENNReal.ofReal ‖boxIntervalGreenDifference e z x x A‖ ∂μ)≤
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
    _ ≤ (∫⁻ A, scalarSquarePower (q/3) (boxIntervalGreenDifference e z x x A) ∂μ)^t *
        (∫⁻ A, scalarSquarePower (3/4) (boxIntervalGreenDifference e z x x A) ∂μ)^(1-t) :=
      lintegral_ofReal_norm_le_of_two_moments μ _ (measurable_boxIntervalGreenDifference e z x x)
        (by positivity) (by linarith)
    _ ≤ ENNReal.ofReal (P*Real.exp (-(c/9)*(D:ℝ)/W))*ENNReal.ofReal Q :=
      mul_le_mul' ((ENNReal.rpow_le_rpow hSmall ht₀).trans hA)
        ((ENNReal.rpow_le_rpow hLarge (by linarith)).trans hB)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold P Q
      ring

theorem lintegral_openIntervalGreenDiagonal_norm_le (hW : 0<W) (z : ℂ) (s : ℕ) (hr : s+r≤ℓ)
    (x : Site W r) (D : ℕ) {q C c : ℝ} (hq : 0<q) (hq' : q≤3/8) (hC : 0<C) (hc : 0≤c)
    {K : Set ℂ} (hz : z∈K) (hDecay : GaussianBoxBlockDecay W K q C c)
    (hNear : ∀ u : Site W r, ∀ v : RestrictionExterior (boxIntervalSiteEmbedding W s hr),
      OpenAdjacent (boxIntervalSiteEmbedding W s hr u).1 v.val.1 → D≤openBlockDistance x.1 u.1) :
    (∫⁻ A, ENNReal.ofReal ‖boxIntervalGreenDifference (boxIntervalSiteEmbedding W s hr) z x x A‖
      ∂openMatrixLaw W ℓ)≤ENNReal.ofReal (1440*(max 1 C)^2*(W:ℝ)^39*Real.exp (-(c/9)*D/W)) := by
  let e := boxIntervalSiteEmbedding W s hr
  have hMap : MeasurePreserving (fun A : BandMatrix W ℓ ↦ A.submatrix e e)
      (openMatrixLaw W ℓ) (openMatrixLaw W r) :=
    ⟨(continuous_id.matrix_submatrix e e).measurable,openMatrixLaw_map_boxInterval W s hr⟩
  have hFull := (lintegral_boxGreenEntry_le_blockMoment (openMatrixLaw W ℓ) z (e x) (e x)
    (by norm_num : (0:ℝ)≤3/4)).trans ((openBoxResolventBlockMoment_diag_le hW (e x).1 z
      (by norm_num) (by norm_num)).trans (gaussianDiagonalInverseBound_threeQuarters_le hW))
  exact lintegral_boxIntervalGreenDifference_norm_le _ hW e z x D hq hq' hc
    (lintegral_openIntervalGreenDifference_le hW z s hr x x D hq (by linarith) hC hc hz hDecay hNear)
    (lintegral_boxIntervalGreenDifference_threeQuarters_le _ hW e z x hMap hFull)

theorem lintegral_ringIntervalGreenDiagonal_norm_le (hW : 0<W) (z : ℂ) (s : ℕ)
    (hr : s+r≤m+3) (hr' : r<m+3) (x : Site W r) (D : ℕ)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤3/8) (hC : 0<C) (hc : 0≤c)
    {K : Set ℂ} (hz : z∈K) (hDecay : GaussianBoxBlockDecay W K q C c)
    (hNear : ∀ u : Site W r, ∀ v : RestrictionExterior (boxIntervalSiteEmbedding W s hr),
      Adjacent (boxIntervalSiteEmbedding W s hr u).1 v.val.1 → D≤openBlockDistance x.1 u.1) :
    (∫⁻ A, ENNReal.ofReal ‖boxIntervalGreenDifference (boxIntervalSiteEmbedding W s hr) z x x A‖
      ∂matrixLaw W (m+3))≤ENNReal.ofReal (1440*(max 1 C)^2*(W:ℝ)^39*Real.exp (-(c/9)*D/W)) := by
  let e := boxIntervalSiteEmbedding W s hr
  have hMap : MeasurePreserving (fun A : BandMatrix W (m+3) ↦ A.submatrix e e)
      (matrixLaw W (m+3)) (openMatrixLaw W r) :=
    ⟨(continuous_id.matrix_submatrix e e).measurable,matrixLaw_map_boxInterval W s hr hr'⟩
  have hFull := (lintegral_boxGreenEntry_le_blockMoment (matrixLaw W (m+3)) z (e x) (e x)
    (by norm_num : (0:ℝ)≤3/4)).trans ((ringBoxResolventBlockMoment_diag_le hW (e x).1 z
      (by norm_num) (by norm_num)).trans (gaussianDiagonalInverseBound_threeQuarters_le hW))
  exact lintegral_boxIntervalGreenDifference_norm_le _ hW e z x D hq hq' hc
    (lintegral_ringIntervalGreenDifference_le hW z s hr hr' x x D hq (by linarith) hC hc hz hDecay hNear)
    (lintegral_boxIntervalGreenDifference_threeQuarters_le _ hW e z x hMap hFull)

/-- The diagonal part of Lemma 3.5 on open and periodic boxes
coupled to their principal block intervals. -/
theorem exists_boxIntervalGreenDiagonal_locality_allWidths {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ C>0, ∃ c>0, ∀ W : ℕ, 0<W → ∀ z : ℂ, ‖z‖^2≤1-δ →
      (∀ ℓ r s : ℕ, ∀ hr : s+r≤ℓ, ∀ x : Site W r,
        (∫⁻ A, ENNReal.ofReal ‖boxIntervalGreenDifference (boxIntervalSiteEmbedding W s hr) z x x A‖
          ∂openMatrixLaw W ℓ) ≤
          ENNReal.ofReal (C*(W:ℝ)^39*Real.exp (-c*blockDistanceToIntervalEnds x.1/W))) ∧
      (∀ m r s : ℕ, ∀ hr : s+r≤m+3, r<m+3 → ∀ x : Site W r,
        (∫⁻ A, ENNReal.ofReal ‖boxIntervalGreenDifference (boxIntervalSiteEmbedding W s hr) z x x A‖
          ∂matrixLaw W (m+3)) ≤
          ENNReal.ofReal (C*(W:ℝ)^39*Real.exp (-c*blockDistanceToIntervalEnds x.1/W))) := by
  obtain ⟨q,hq,hq',C,hC,c,hc,hDecay⟩ := exists_gaussianBoxBlockDecay_allWidths hδ hδ'
  refine ⟨1440*(max 1 C)^2,by positivity,c/9,by positivity,?_⟩
  intro W hW z hz
  constructor
  · intro ℓ r s hr x
    exact lintegral_openIntervalGreenDiagonal_norm_le hW z s hr x (blockDistanceToIntervalEnds x.1)
      hq hq' hC hc.le hz (hDecay W hW)
      (fun u v hu ↦ blockDistanceToIntervalEnds_le x u (openAdjacent_intervalExterior_boundary s hr u v hu))
  · intro m r s hr hr' x
    exact lintegral_ringIntervalGreenDiagonal_norm_le hW z s hr hr' x (blockDistanceToIntervalEnds x.1)
      hq hq' hC hc.le hz (hDecay W hW)
      (fun u v hu ↦ blockDistanceToIntervalEnds_le x u (adjacent_intervalExterior_boundary s hr u v hu))

end NHBandPoisson
