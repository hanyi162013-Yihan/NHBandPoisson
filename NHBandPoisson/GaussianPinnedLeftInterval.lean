module

public import NHBandPoisson.GaussianPinnedLeftLocality

/-! The conditioned left vectors in open and periodic Gaussian boxes
have exponentially small coordinate differences at an interior pin. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W ℓ r m : ℕ}

private theorem leftPrefactor_le (hW : 0<W) (C : ℝ) (t : ℝ) :
    ((3*W:ℕ):ℝ≥0∞) *
        ((ENNReal.ofReal (140*(W:ℝ)^2) * ENNReal.ofReal (72*(max 1 C)^2*(W:ℝ)^81*Real.exp t))^(1/2 : ℝ) *
          (ENNReal.ofReal (max 1 C*(W:ℝ)^38))^(1/2 : ℝ) +
          (((35*W:ℕ):ℝ≥0∞))^(1/2 : ℝ) *
          (ENNReal.ofReal (12*(max 1 C)^2*(W:ℝ)^79*Real.exp t))^(1/2 : ℝ)) ≤
      ENNReal.ofReal (31500*(max 1 C)^3*(W:ℝ)^122*Real.exp (t/2)) := by
  let U := max 1 C
  let w : ℝ := W
  let P := 10080*U^2*w^83
  let M := U*w^38
  let E := 12*U^2*w^79
  have hU : 1≤U := le_max_left ..
  have hw : 1≤w := by
    change (1:ℝ)≤(W:ℝ)
    exact_mod_cast hW
  have hP : 1≤P := by
    unfold P
    exact (by norm_num : (1:ℝ)≤10080*1*1).trans
      (by gcongr <;> exact one_le_pow₀ ‹_›)
  have hM : 1≤M := by simpa [M] using mul_le_mul hU (one_le_pow₀ hw : 1≤w^38) zero_le_one (by positivity)
  have hE : 1≤E := one_le_minorDifferencePrefactor hW C
  rw [← ENNReal.ofReal_mul (by positivity)]
  have he : 140*(W:ℝ)^2*(72*(max 1 C)^2*(W:ℝ)^81*Real.exp t)=P*Real.exp t := by
    unfold P U w
    ring
  rw [he]
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  rw [show (3:ℝ≥0∞)*W=ENNReal.ofReal (3*w) by
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3)]
    simp [w]]
  rw [show (35:ℝ≥0∞)*W=ENNReal.ofReal (35*w) by
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤35)]
    simp [w]]
  have hMRoot : (ENNReal.ofReal M)^(1/2 : ℝ)≤ENNReal.ofReal M := by
    simpa only [Real.exp_zero,mul_one,zero_div] using ofReal_expEnvelope_root_le M 0 hM
  have hKRoot : (ENNReal.ofReal (35*w))^(1/2 : ℝ)≤ENNReal.ofReal (35*w) := by
    simpa only [Real.exp_zero,mul_one,zero_div] using ofReal_expEnvelope_root_le (35*w) 0 (by linarith)
  change ENNReal.ofReal (3*w) *
    ((ENNReal.ofReal (P*Real.exp t))^(1/2 : ℝ)*(ENNReal.ofReal M)^(1/2 : ℝ)+
      (ENNReal.ofReal (35*w))^(1/2 : ℝ)*(ENNReal.ofReal (E*Real.exp t))^(1/2 : ℝ))≤_
  refine (mul_le_mul_right (add_le_add
    (mul_le_mul' (ofReal_expEnvelope_root_le P t hP) hMRoot)
    (mul_le_mul' hKRoot (ofReal_expEnvelope_root_le E t hE))) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0≤P*Real.exp (t/2)),
    ← ENNReal.ofReal_mul (by positivity : 0≤35*w),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hpow : w^81≤w^122 := pow_le_pow_right₀ hw (by decide)
  have hU₂ : U^2≤U^3 := pow_le_pow_right₀ hU (by decide)
  have hlow : U^2*w^81≤U^3*w^122 := mul_le_mul hU₂ hpow (by positivity) (by positivity)
  unfold P M E
  change 3*w*(10080*U^2*w^83*Real.exp (t/2)*(U*w^38)
    +35*w*(12*U^2*w^79*Real.exp (t/2)))≤31500*U^3*w^122*Real.exp (t/2)
  calc
    _ = (30240*(U^3*w^122)+1260*(U^2*w^81))*Real.exp (t/2) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      linarith

theorem lintegral_leftDifference_le_of_minorMoments
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (μ : Measure (BandMatrix W ℓ)) [IsProbabilityMeasure μ] (hW : 0<W)
    (e : Site W r ↪ Site W ℓ) (a : Site W r) (x : DeletedSite a)
    (hAdj : ∀ y : Site W r, R (e a).1 (e y).1 ↔ OpenAdjacent a.1 y.1)
    (hNoCut : ∀ v : RestrictionExterior e, ¬R (e a).1 v.val.1)
    (z : ℂ) (hz : ‖z‖≤1) {q C c : ℝ} (hq : 0<q) (hq' : q≤1) (hC : 0<C) (hc : 0≤c)
    (d : Fin ℓ → Fin ℓ → ℕ) (hFull : BoxMinorEntryDecay μ d z (e a) q C c)
    (D : ℕ)
    (hRight : ∀ y : Site W r, OpenAdjacent a.1 y.1 →
      (∫⁻ A, scalarSquarePower (q/6) (boxIntervalPinnedCandidateDifference e z a y A) ∂μ)≤
        ENNReal.ofReal (72*(max 1 C)^2*(W:ℝ)^81*Real.exp (-(c/6)*D/W)))
    (hDiff : ∀ y∈activeMinorSites OpenAdjacent a, (∫⁻ A, scalarSquarePower (q/3)
      (boxIntervalMinorGreenDifference e z a y x A) ∂μ)≤
        ENNReal.ofReal (12*(max 1 C)^2*(W:ℝ)^79*Real.exp (-(c/3)*D/W))) :
    (∫⁻ p, scalarSquarePower (q/12)
      (boxIntervalGaussianPinnedLeftDifference R e a hAdj hNoCut z x.val p.1 p.2)
      ∂μ.prod (Measure.pi (fun _ : AdjacentRowColumns R (e a) ↦ entryLaw W)))≤
      ENNReal.ofReal (31500*(max 1 C)^3*(W:ℝ)^122*Real.exp (-(c/12)*D/W)) := by
  let t := -(c/6)*(D:ℝ)/W
  let M := max 1 C*(W:ℝ)^38
  let E := 12*(max 1 C)^2*(W:ℝ)^79
  have hw : (1:ℝ)≤W := by exact_mod_cast hW
  have hM : 1≤M := by
    simpa [M] using mul_le_mul (le_max_left (1:ℝ) C)
      (one_le_pow₀ hw : 1≤(W:ℝ)^38) zero_le_one (by positivity)
  have hSmall : 0<q/6 := by positivity
  have hDiv₆ : q/6/q=1/6 := by field_simp [hq.ne']
  have hDiv₂ : q/6/(q/3)=1/2 := by
    field_simp [hq.ne']
    norm_num
  have hM' (y : DeletedSite a) (_hy : y∈activeMinorSites OpenAdjacent a) :
      (∫⁻ A, scalarSquarePower (q/6)
        (boxMinorGreenEntry z (e a) (restrictionOmitEmbedding e a y) (restrictionOmitEmbedding e a x) A) ∂μ)≤
        ENNReal.ofReal M := by
    refine (lintegral_scalarSquarePower_le_largerPower μ _ (measurable_boxMinorGreenEntry z _ _ _)
      hSmall (by linarith : q/6≤q)).trans ?_
    rw [hDiv₆]
    have hBase := (hFull.le_prefactor hC.le hc (restrictionOmitEmbedding e a y)
      (restrictionOmitEmbedding e a x)).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right 1 C) (by positivity)))
    refine (ENNReal.rpow_le_rpow hBase (by norm_num)).trans ?_
    simpa only [Real.exp_zero,mul_one,zero_mul] using ofReal_expEnvelope_rpow_le M 0 hM
      (by norm_num : (0:ℝ)≤1/6) (by norm_num)
  have hE' (y : DeletedSite a) (hy : y∈activeMinorSites OpenAdjacent a) :
      (∫⁻ A, scalarSquarePower (q/6) (boxIntervalMinorGreenDifference e z a y x A) ∂μ)≤
        ENNReal.ofReal (E*Real.exp t) := by
    refine (lintegral_scalarSquarePower_le_largerPower μ _ (measurable_boxIntervalMinorGreenDifference e z a y x)
      hSmall (by linarith : q/6≤q/3)).trans ?_
    rw [hDiv₂]
    refine (ENNReal.rpow_le_rpow (hDiff y hy) (by norm_num)).trans ?_
    rw [show -(c/3)*(D:ℝ)/W=t*2 by unfold t; ring]
    simpa only [mul_div_cancel_right₀ _ (by norm_num : (2:ℝ)≠0)] using
      ofReal_expEnvelope_root_le E (t*2) (one_le_minorDifferencePrefactor hW C)
  have h := lintegral_boxIntervalGaussianPinnedLeftDifference_le R μ hW e a x hAdj hNoCut
    z hz hSmall (by linarith) (ENNReal.ofReal (72*(max 1 C)^2*(W:ℝ)^81*Real.exp t))
    (ENNReal.ofReal M) (ENNReal.ofReal (E*Real.exp t)) hRight hM' hE'
  rw [show q/6/2=q/12 by ring] at h
  have hT : t/2=-(c/12)*(D:ℝ)/W := by unfold t; ring
  exact h.trans (hT ▸ leftPrefactor_le hW C t)

theorem lintegral_openIntervalGaussianPinnedLeftDifference_le (hW : 0<W)
    (z : ℂ) (hz : ‖z‖≤1) (s : ℕ) (hr : s+r≤ℓ) (a : Site W r) (x : DeletedSite a)
    (ha : 0<blockDistanceToIntervalEnds a.1)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤1) (hC : 0<C) (hc : 0≤c)
    (hSub : BoxMinorEntryDecay (openMatrixLaw W r) openBlockDistance z a q C c)
    (hFull : BoxMinorEntryDecay (openMatrixLaw W ℓ) openBlockDistance z (boxIntervalSiteEmbedding W s hr a) q C c) :
    let e := boxIntervalSiteEmbedding W s hr
    (∫⁻ p, scalarSquarePower (q/12)
      (boxIntervalGaussianPinnedLeftDifference OpenAdjacent e a
        (fun y ↦ openAdjacent_boxInterval_iff s hr a.1 y.1)
        (fun v hv ↦ interior_not_intervalBoundary ha (openAdjacent_intervalExterior_boundary s hr a v hv))
        z x.val p.1 p.2)
      ∂(openMatrixLaw W ℓ).prod (Measure.pi (fun _ : AdjacentRowColumns OpenAdjacent (e a) ↦ entryLaw W)))≤
      ENNReal.ofReal (31500*(max 1 C)^3*(W:ℝ)^122*Real.exp (-(c/12)*(blockDistanceToIntervalEnds a.1-1:ℕ)/W)) := by
  dsimp only
  refine lintegral_leftDifference_le_of_minorMoments OpenAdjacent _ hW _ a x _ _ z hz hq hq' hC hc
    openBlockDistance hFull _ (fun y _ ↦ lintegral_openIntervalPinnedCandidateDifference_le
      hW z s hr a y ha hq hq' hC hc hSub hFull) ?_
  intro y hy
  exact lintegral_openIntervalMinorGreenDifference_le hW z s hr a y x _ hq hq' hC hc hSub hFull
    (fun u v hu ↦ intervalEnds_sub_one_le_of_adjacent (Finset.mem_filter.mp hy).2
      (openAdjacent_intervalExterior_boundary s hr u v hu))

theorem lintegral_ringIntervalGaussianPinnedLeftDifference_le (hW : 0<W)
    (z : ℂ) (hz : ‖z‖≤1) (s : ℕ) (hr : s+r≤m+3) (hr' : r<m+3) (a : Site W r) (x : DeletedSite a)
    (ha : 0<blockDistanceToIntervalEnds a.1)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤1) (hC : 0<C) (hc : 0≤c)
    (hSub : BoxMinorEntryDecay (openMatrixLaw W r) openBlockDistance z a q C c)
    (hFull : BoxMinorEntryDecay (matrixLaw W (m+3)) cyclicBlockDistance z (boxIntervalSiteEmbedding W s hr a) q C c) :
    let e := boxIntervalSiteEmbedding W s hr
    (∫⁻ p, scalarSquarePower (q/12)
      (boxIntervalGaussianPinnedLeftDifference Adjacent e a
        (fun y ↦ adjacent_boxInterval_iff s hr hr' a.1 y.1)
        (fun v hv ↦ interior_not_intervalBoundary ha (adjacent_intervalExterior_boundary s hr a v hv))
        z x.val p.1 p.2)
      ∂(matrixLaw W (m+3)).prod (Measure.pi (fun _ : AdjacentRowColumns Adjacent (e a) ↦ entryLaw W)))≤
      ENNReal.ofReal (31500*(max 1 C)^3*(W:ℝ)^122*Real.exp (-(c/12)*(blockDistanceToIntervalEnds a.1-1:ℕ)/W)) := by
  dsimp only
  refine lintegral_leftDifference_le_of_minorMoments Adjacent _ hW _ a x _ _ z hz hq hq' hC hc
    cyclicBlockDistance hFull _ (fun y _ ↦ lintegral_ringIntervalPinnedCandidateDifference_le
      hW z s hr hr' a y ha hq hq' hC hc hSub hFull) ?_
  intro y hy
  exact lintegral_ringIntervalMinorGreenDifference_le hW z s hr hr' a y x _ hq hq' hC hc hSub hFull
    (fun u v hu ↦ intervalEnds_sub_one_le_of_adjacent (Finset.mem_filter.mp hy).2
      (adjacent_intervalExterior_boundary s hr u v hu))

end NHBandPoisson
