module

public import NHBandPoisson.PinnedCandidateDecay
public import NHBandPoisson.SiteBlockDistance

/-! Spatial decay for both resolvent ratios in (3.8). -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def pinnedResolventColumnRatio (z : ℂ) (a x : Site W ℓ) (A : BandMatrix W ℓ) : ℂ :=
  (shiftedBandMatrix A z)⁻¹ x a / (shiftedBandMatrix A z)⁻¹ a a

noncomputable def pinnedResolventRowRatio (z : ℂ) (a x : Site W ℓ) (A : BandMatrix W ℓ) : ℂ :=
  (shiftedBandMatrix A z)⁻¹ a x / (shiftedBandMatrix A z)⁻¹ a a

theorem measurable_pinnedResolventColumnRatio (z : ℂ) (a x : Site W ℓ) :
    Measurable (pinnedResolventColumnRatio z a x) := by
  have h := measurable_complexMatrixInverse.comp (continuous_shiftedBandMatrix (W := W) (ℓ := ℓ) z).measurable
  exact (h.eval_matrix (i := x) (j := a)).div (h.eval_matrix (i := a) (j := a))

theorem pinnedResolventColumnRatio_transpose (z : ℂ) (a x : Site W ℓ) (A : BandMatrix W ℓ) :
    pinnedResolventColumnRatio z a x Aᵀ=pinnedResolventRowRatio z a x A := by
  unfold pinnedResolventColumnRatio pinnedResolventRowRatio
  rw [shiftedBandMatrix_transpose,← Matrix.transpose_nonsing_inv]
  rfl

theorem lintegral_pinnedResolventRatios_le (μ : Measure (BandMatrix W ℓ)) (z : ℂ)
    (a x : Site W ℓ) (p : ℝ) (D : ℝ≥0∞)
    (hTranspose : μ.map Matrix.transpose=μ)
    (hDet : ∀ᵐ A ∂μ, (principalMinor (shiftedBandMatrix A z) a).det ≠ 0 ∧ (shiftedBandMatrix A z).det ≠ 0)
    (hBound : (∫⁻ A, scalarSquarePower p (pinnedRowCandidate A z a x) ∂μ)≤D) :
    (∫⁻ A, scalarSquarePower p (pinnedResolventColumnRatio z a x A) +
      scalarSquarePower p (pinnedResolventRowRatio z a x A) ∂μ)≤2*D := by
  let F (A : BandMatrix W ℓ) := scalarSquarePower p (pinnedResolventColumnRatio z a x A)
  let G (A : BandMatrix W ℓ) := scalarSquarePower p (pinnedResolventRowRatio z a x A)
  have hF : Measurable F := (measurable_scalarSquarePower p).comp (measurable_pinnedResolventColumnRatio z a x)
  have hM : MeasurePreserving (Matrix.transpose : BandMatrix W ℓ → BandMatrix W ℓ) μ μ :=
    ⟨continuous_id.matrix_transpose.measurable,hTranspose⟩
  have hG : (∫⁻ A, G A ∂μ)=(∫⁻ A, F A ∂μ) := by
    have h := hM.lintegral_comp hF
    simp only [F,pinnedResolventColumnRatio_transpose] at h
    exact h
  have hC : (∫⁻ A, F A ∂μ)≤D := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hBound
    filter_upwards [hDet] with A hA
    exact congrArg (scalarSquarePower p)
      (resolvent_entry_div_diagonal_eq_pinnedRowCandidate A z a x hA.1 hA.2)
  change (∫⁻ A, F A+G A ∂μ)≤_
  rw [lintegral_add_left hF G,hG,two_mul]
  exact add_le_add hC hC

theorem exp_decay_block_le_site {W d D : ℕ} (hW : 0<W) {c : ℝ} (hc : 0≤c)
    (hd : D≤W*(d+1)) :
    Real.exp (-c*d/W)≤Real.exp c*Real.exp (-c*D/(W:ℝ)^2) := by
  let w : ℝ := W
  have hw : 1≤w := by
    change (1:ℝ)≤(W:ℝ)
    exact_mod_cast hW
  have hw₀ : 0<w := zero_lt_one.trans_le hw
  have hd' : (D:ℝ)≤w*((d:ℝ)+1) := by
    change (D:ℝ)≤(W:ℝ)*((d:ℝ)+1)
    exact_mod_cast hd
  have hA : (D:ℝ)-w*d≤w := by linarith
  have hB : c*w≤c*w^2 := mul_le_mul_of_nonneg_left
    (by simpa only [one_mul,pow_two] using mul_le_mul_of_nonneg_right hw hw₀.le) hc
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change -c*d/w ≤ c + -c*D/w^2
  have hCalc : -c*d/w + c*D/w^2 = c*((D:ℝ)-w*d)/w^2 := by field_simp [hw₀.ne']; ring
  have hFinal : -c*d/w+c*D/w^2≤c := by
    rw [hCalc]
    exact (div_le_iff₀ (by positivity : 0<w^2)).mpr
      ((mul_le_mul_of_nonneg_left hA hc).trans hB)
  rw [show -c*(D:ℝ)/w^2 = -(c*D/w^2) by rw [neg_mul,neg_div]]
  linarith

theorem lintegral_openPinnedResolventRatios_le (hW : 0<W) (z : ℂ) (a x : Site W ℓ)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤1/2) (hc : 0<c)
    (hMinor : ∀ u v : DeletedSite a,
      (∫⁻ A, scalarSquarePower q ((principalMinor (shiftedBandMatrix A z) a)⁻¹ u v) ∂openMatrixLaw W ℓ) ≤
        ENNReal.ofReal (C*(W:ℝ)^38*Real.exp (-c*openBlockDistance u.val.1 v.val.1/W))) :
    (∫⁻ A, scalarSquarePower (q/2) (pinnedResolventColumnRatio z a x A) +
      scalarSquarePower (q/2) (pinnedResolventRowRatio z a x A) ∂openMatrixLaw W ℓ) ≤
      ENNReal.ofReal ((12*max 1 C*Real.exp c)*(W:ℝ)^40*Real.exp (-(c/2)*openSiteDistance x a/(W:ℝ)^2)) := by
  have hPin := lintegral_pinnedRowCandidate_le_of_minorDecay OpenAdjacent
    (fun {_ _} h ↦ openAdjacent_comm.mp h) hW z a x openBlockDistance (openBlockDistance_self a.1)
    openBlockDistance_triangle (fun u hu ↦ openBlockDistance_le_one_of_adjacent (openAdjacent_comm.mp hu))
    (card_open_minorBlockNeighbors_le_two a.1) hq hq' hc (ae_openMatrixLaw_supported W ℓ) hMinor
  have hDet : ∀ᵐ A ∂openMatrixLaw W ℓ, (principalMinor (shiftedBandMatrix A z) a).det ≠ 0 ∧
      (shiftedBandMatrix A z).det ≠ 0 := by
    filter_upwards [ae_openShiftedPrincipalMinor_ne_zero hW z a,ae_open_deletedBlock_det_ne_zero hW z a.1]
      with A h₁ h₂
    exact ⟨h₁,h₂.1⟩
  refine (lintegral_pinnedResolventRatios_le _ z a x _ _
    (openMatrixLaw_map_transpose W ℓ) hDet hPin).trans ?_
  rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
  apply ENNReal.ofReal_le_ofReal
  have hExp := exp_decay_block_le_site hW (by positivity : 0≤c/2) (openSiteDistance_le_blockDistance x a)
  calc
    _ ≤ 2*((6*max 1 C*Real.exp (c/2))*(W:ℝ)^40*
        (Real.exp (c/2)*Real.exp (-(c/2)*openSiteDistance x a/(W:ℝ)^2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp (by positivity)) (by norm_num)
    _ = _ := by
      rw [show Real.exp c=Real.exp (c/2)*Real.exp (c/2) by
        rw [← Real.exp_add,show c/2+c/2=c by ring]]
      ring

theorem lintegral_ringPinnedResolventRatios_le {m : ℕ} [NeZero ((m+3)*W)]
    (hW : 0<W) (z : ℂ) (a x : Site W (m+3))
    {q C c : ℝ} (hq : 0<q) (hq' : q≤1/2) (hc : 0<c)
    (hMinor : ∀ u v : DeletedSite a,
      (∫⁻ A, scalarSquarePower q ((principalMinor (shiftedBandMatrix A z) a)⁻¹ u v) ∂matrixLaw W (m+3)) ≤
        ENNReal.ofReal (C*(W:ℝ)^38*Real.exp (-c*cyclicBlockDistance u.val.1 v.val.1/W))) :
    (∫⁻ A, scalarSquarePower (q/2) (pinnedResolventColumnRatio z a x A) +
      scalarSquarePower (q/2) (pinnedResolventRowRatio z a x A) ∂matrixLaw W (m+3)) ≤
      ENNReal.ofReal ((12*max 1 C*Real.exp c)*(W:ℝ)^40*Real.exp (-(c/2)*cyclicSiteDistance x a/(W:ℝ)^2)) := by
  have hPin := lintegral_pinnedRowCandidate_le_of_minorDecay Adjacent
    (@adjacent_symm (m+3)) hW z a x cyclicBlockDistance (cyclicBlockDistance_self a.1)
    cyclicBlockDistance_triangle (fun u hu ↦ cyclicBlockDistance_le_one_of_adjacent (adjacent_symm hu))
    (card_ring_minorBlockNeighbors_le_two a.1) hq hq' hc (ae_ringMatrixLaw_supported W (m+3)) hMinor
  have hDet : ∀ᵐ A ∂matrixLaw W (m+3), (principalMinor (shiftedBandMatrix A z) a).det ≠ 0 ∧
      (shiftedBandMatrix A z).det ≠ 0 := by
    filter_upwards [ae_ringShiftedPrincipalMinor_ne_zero hW z a,ae_ring_deletedBlock_det_ne_zero hW z a.1]
      with A h₁ h₂
    exact ⟨h₁,h₂.1⟩
  refine (lintegral_pinnedResolventRatios_le _ z a x _ _
    (matrixLaw_map_transpose W (m+3)) hDet hPin).trans ?_
  rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
  apply ENNReal.ofReal_le_ofReal
  have hExp := exp_decay_block_le_site hW (by positivity : 0≤c/2) (cyclicSiteDistance_le_blockDistance x a)
  calc
    _ ≤ 2*((6*max 1 C*Real.exp (c/2))*(W:ℝ)^40*
        (Real.exp (c/2)*Real.exp (-(c/2)*cyclicSiteDistance x a/(W:ℝ)^2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp (by positivity)) (by norm_num)
    _ = _ := by
      rw [show Real.exp c=Real.exp (c/2)*Real.exp (c/2) by
        rw [← Real.exp_add,show c/2+c/2=c by ring]]
      ring

/-- Both pinned ratios have exponential decay at the scalar-site scale
in (3.8), with a common exponent for all widths. -/
theorem exists_pinnedResolventRatio_spatialDecay_allWidths {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ p : ℝ, 0<p ∧ p≤3/32 ∧ ∃ C>0, ∃ c>0, ∀ W : ℕ, ∀ hW : 0<W, ∀ z : ℂ, ‖z‖^2≤1-δ →
      (∀ ℓ : ℕ, ∀ a x : Site W ℓ,
        (∫⁻ A, scalarSquarePower p (pinnedResolventColumnRatio z a x A) +
          scalarSquarePower p (pinnedResolventRowRatio z a x A) ∂openMatrixLaw W ℓ) ≤
          ENNReal.ofReal (C*(W:ℝ)^40*Real.exp (-c*openSiteDistance x a/(W:ℝ)^2))) ∧
      (∀ m : ℕ, ∀ a x : Site W (m+3),
        (∫⁻ A, scalarSquarePower p (pinnedResolventColumnRatio z a x A) +
          scalarSquarePower p (pinnedResolventRowRatio z a x A) ∂matrixLaw W (m+3)) ≤
          ENNReal.ofReal (C*(W:ℝ)^40*Real.exp
            (-c * @cyclicSiteDistance W (m+3) ⟨(Nat.mul_pos (by omega) hW).ne'⟩ x a/(W:ℝ)^2))) := by
  obtain ⟨q,hq,hq',C,_,c,hc,hMinor⟩ := exists_siteMinor_spatialDecay_allWidths hδ hδ'
  refine ⟨q/2,by positivity,by linarith,12*max 1 C*Real.exp c,by positivity,c/2,by positivity,?_⟩
  intro W hW z hz
  have h := hMinor W hW z hz
  constructor
  · intro ℓ a x
    exact lintegral_openPinnedResolventRatios_le hW z a x hq (by linarith) hc (h.1 ℓ a)
  · intro m a x
    have : NeZero ((m+3)*W) := ⟨(Nat.mul_pos (by omega) hW).ne'⟩
    exact lintegral_ringPinnedResolventRatios_le hW z a x hq (by linarith) hc (h.2 m a)

end NHBandPoisson
