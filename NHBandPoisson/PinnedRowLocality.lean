module

public import NHBandPoisson.PinnedWeightUniformMoment
public import NHBandPoisson.PinnedSampleIntervalRestriction
public import NHBandPoisson.SiteMinorSpatialDecay
public import NHBandPoisson.OpenPinnedRowActualCuts

/-! Uniform absolute comparisons under the shared-noise coupling, also
when a pin is at an endpoint of the restricted interval. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ m r : ℕ}

private theorem lintegral_openPinnedWeight_width_bound (hW : 0<W) (z : ℂ) (hz : ‖z‖≤1)
    (a : Site W ℓ) (k : ℕ) (hk : 1≤k) (hk' : k≤2)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤1/2) (hc : 0<c)
    (hMinor : BoxMinorEntryDecay (openMatrixLaw W ℓ) openBlockDistance z a q C c) :
    (∫⁻ p,ENNReal.ofReal (gaussianPinnedSampleWeight OpenAdjacent z a k p)
      ∂gaussianPinnedSampleLaw OpenAdjacent a (openMatrixLaw W ℓ))≤
      ENNReal.ofReal (pinnedWeightDecayConstant C c*(W:ℝ)^636) := by
  let t := (c/12)/(W:ℝ)
  have ht : 0<t/8 := by dsimp [t]; positivity
  have hSum := sum_site_decay_le_of_block_decay (W := W) (openBlockDistance a.1) (t/8) _
    ((sum_openBlockDecay_le a.1 ht).trans (min_le_right ..))
  have hExp (d : ℕ) : -(c/12)*(d:ℝ)/W= -t*d := by unfold t; ring
  exact lintegral_gaussianPinnedSampleWeight_le_of_spatial_moments OpenAdjacent (openMatrixLaw W ℓ)
    hW z a (Or.inl rfl) k hk hk' (show 0≤q/12 by positivity) (by linarith) hc
    (fun x ↦ openBlockDistance a.1 x.1) hSum (fun x ↦ by
      simpa only [hExp,t,gaussianPinnedSampleLeft,gaussianPinnedSampleRight,gaussianPinnedSampleLaw] using
        lintegral_openGaussianPinnedVectors_spatial_le hW z hz a x hq hq' hc hMinor)

private theorem lintegral_ringPinnedWeight_width_bound (hW : 0<W) (z : ℂ) (hz : ‖z‖≤1)
    (a : Site W (m+3)) (k : ℕ) (hk : 1≤k) (hk' : k≤2)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤1/2) (hc : 0<c)
    (hMinor : BoxMinorEntryDecay (matrixLaw W (m+3)) cyclicBlockDistance z a q C c) :
    (∫⁻ p,ENNReal.ofReal (gaussianPinnedSampleWeight Adjacent z a k p)
      ∂gaussianPinnedSampleLaw Adjacent a (matrixLaw W (m+3)))≤
      ENNReal.ofReal (pinnedWeightDecayConstant C c*(W:ℝ)^636) := by
  let t := (c/12)/(W:ℝ)
  have ht : 0<t/8 := by dsimp [t]; positivity
  have hSum := sum_site_decay_le_of_block_decay (W := W) (cyclicBlockDistance a.1) (t/8) _
    ((sum_cyclicBlockDecay_le a.1 ht).trans (min_le_right ..))
  have hExp (d : ℕ) : -(c/12)*(d:ℝ)/W= -t*d := by unfold t; ring
  exact lintegral_gaussianPinnedSampleWeight_le_of_spatial_moments Adjacent (matrixLaw W (m+3))
    hW z a (Or.inl rfl) k hk hk' (show 0≤q/12 by positivity) (by linarith) hc
    (fun x ↦ cyclicBlockDistance a.1 x.1) hSum (fun x ↦ by
      simpa only [hExp,t,gaussianPinnedSampleLeft,gaussianPinnedSampleRight,gaussianPinnedSampleLaw] using
        lintegral_ringGaussianPinnedVectors_spatial_le hW z hz a x hq hq' hc hMinor)

private theorem lintegral_abs_sub_le_of_nonneg_marginals {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    (T : X → Y) (hT : MeasurePreserving T μ ν) (F : X → ℝ) (G : Y → ℝ)
    (hF : Measurable F) (hG : Measurable G) (hF₀ : ∀ x,0≤F x) (hG₀ : ∀ y,0≤G y)
    (B : ℝ≥0∞) (h₁ : (∫⁻ x,ENNReal.ofReal (F x) ∂μ)≤B) (h₂ : (∫⁻ y,ENNReal.ofReal (G y) ∂ν)≤B) :
    (∫⁻ x,ENNReal.ofReal |F x-G (T x)| ∂μ) ≤ B+B := by
  have hM : Measurable (fun x ↦ ENNReal.ofReal (F x)) := ENNReal.measurable_ofReal.comp hF
  have hN : Measurable (fun x ↦ ENNReal.ofReal (G x)) := ENNReal.measurable_ofReal.comp hG
  calc
    _ ≤ ∫⁻ x,ENNReal.ofReal (F x)+ENNReal.ofReal (G (T x)) ∂μ := by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal |F x-G (T x)|≤ENNReal.ofReal (F x)+ENNReal.ofReal (G (T x))
      rw [← ENNReal.ofReal_add (hF₀ x) (hG₀ (T x))]
      apply ENNReal.ofReal_le_ofReal
      exact abs_le.mpr ⟨by linarith only [hF₀ x],by linarith only [hG₀ (T x)]⟩
    _ = (∫⁻ x,ENNReal.ofReal (F x) ∂μ)+(∫⁻ y,ENNReal.ofReal (G y) ∂ν) := by
      rw [lintegral_add_left hM,hT.lintegral_comp hN]
    _ ≤ _ := add_le_add h₁ h₂

private theorem pinnedWeightIntervalEnvelope_le (hW : 0<W) {c : ℝ} (hc : 0<c)
    (C : ℝ) {k : ℕ} (hk : k≤2) (d : ℕ) (hd : 0<d) :
    pinnedWeightLocalityPrefactor W k C c*Real.exp (-(((c/12)/W)*(d-1:ℕ))/16)≤
      (2*pinnedWeightDecayConstant C c*Real.exp (c/192))*(W:ℝ)^636*
        Real.exp (-(c/192)*(d:ℝ)/W) := by
  have hw : 1≤(W:ℝ) := by exact_mod_cast hW
  have hDiv : (c/192)/(W:ℝ)≤c/192 := div_le_self (by positivity) hw
  have hE : -(((c/12)/(W:ℝ))*(d-1:ℕ))/16≤c/192-(c/192)*(d:ℝ)/W := by
    rw [Nat.cast_sub (by omega : 1≤d),Nat.cast_one]
    calc
      _ = -(c/192)*(d:ℝ)/W+(c/192)/W := by ring
      _ ≤ -(c/192)*(d:ℝ)/W+c/192 := add_le_add le_rfl hDiv
      _ = _ := by ring
  have hC := pinnedWeightDecayConstant_pos C hc
  calc
    _ ≤ pinnedWeightDecayConstant C c*(W:ℝ)^636*Real.exp (c/192-(c/192)*(d:ℝ)/W) :=
      mul_le_mul (pinnedWeightLocalityPrefactor_le_polynomial hW hk C hc) (Real.exp_le_exp.mpr hE)
        (Real.exp_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [sub_eq_add_neg,Real.exp_add,show -((c/192)*(d:ℝ)/W)=-(c/192)*(d:ℝ)/W by ring]
      have hm : 0≤pinnedWeightDecayConstant C c*(W:ℝ)^636*Real.exp (c/192)*
          Real.exp (-(c/192)*(d:ℝ)/W) := by positivity
      calc
        _ = 1*(pinnedWeightDecayConstant C c*(W:ℝ)^636*Real.exp (c/192)*
            Real.exp (-(c/192)*(d:ℝ)/W)) := by ring
        _ ≤ 2*(pinnedWeightDecayConstant C c*(W:ℝ)^636*Real.exp (c/192)*
            Real.exp (-(c/192)*(d:ℝ)/W)) := mul_le_mul_of_nonneg_right (by norm_num) hm
        _ = _ := by ring

/-- Both powers of the pinned row weight are local at every positive width. -/
theorem exists_pinnedRowWeight_locality_allWidths {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ B>0, ∃ b>0, ∀ W : ℕ, 0<W → ∀ z∈bulk δ,
      (∀ ℓ r s : ℕ, ∀ hr : s+r≤ℓ, ∀ a : Site W r, ∀ k : ℕ, 1≤k → k≤2 →
        let e := boxIntervalSiteEmbedding W s hr
        let T := gaussianPinnedSampleRestrictNoise OpenAdjacent e a
          (fun y ↦ (openAdjacent_boxInterval_iff s hr a.1 y.1).mpr)
        (∫⁻ p,ENNReal.ofReal |gaussianPinnedSampleWeight OpenAdjacent z (e a) k p-
            gaussianPinnedSampleWeight OpenAdjacent z a k (T p)|
          ∂gaussianPinnedSampleLaw OpenAdjacent (e a) (openMatrixLaw W ℓ))≤
          ENNReal.ofReal (B*(W:ℝ)^636*Real.exp (-b*openIntervalCutMargin ℓ s a.1/W))) ∧
      (∀ m r s : ℕ, ∀ hr : s+r≤m+3, ∀ hr' : r<m+3, ∀ a : Site W r, ∀ k : ℕ, 1≤k → k≤2 →
        let e := boxIntervalSiteEmbedding W s hr
        let T := gaussianPinnedSampleRestrictNoise Adjacent e a
          (fun y ↦ (adjacent_boxInterval_iff s hr hr' a.1 y.1).mpr)
        (∫⁻ p,ENNReal.ofReal |gaussianPinnedSampleWeight Adjacent z (e a) k p-
            gaussianPinnedSampleWeight OpenAdjacent z a k (T p)|
          ∂gaussianPinnedSampleLaw Adjacent (e a) (matrixLaw W (m+3)))≤
          ENNReal.ofReal (B*(W:ℝ)^636*Real.exp (-b*blockDistanceToIntervalEnds a.1/W))) := by
  obtain ⟨q,hq,hq',C,hC,c,hc,hMinor⟩ := exists_siteMinor_spatialDecay_allWidths hδ hδ'
  let B := 2*pinnedWeightDecayConstant C c*Real.exp (c/192)
  have hP := pinnedWeightDecayConstant_pos C hc
  refine ⟨B,by dsimp [B]; positivity,c/192,by positivity,?_⟩
  intro W hW z hz
  have hz₁ : ‖z‖≤1 := by
    change ‖z‖^2≤1-δ at hz
    nlinarith only [hz,hδ,norm_nonneg z]
  have hq₂ : q≤1/2 := by linarith
  obtain ⟨hOpen,hRing⟩ := hMinor W hW z hz
  let A := pinnedWeightDecayConstant C c*(W:ℝ)^636
  have hA : 0≤A := by dsimp [A]; positivity
  have hBound₀ : ENNReal.ofReal A + ENNReal.ofReal A ≤ ENNReal.ofReal (B*(W:ℝ)^636) := by
    rw [← ENNReal.ofReal_add hA hA]
    apply ENNReal.ofReal_le_ofReal
    have hE : 1≤Real.exp (c/192) := Real.one_le_exp (by positivity)
    dsimp only [A,B]
    nlinarith only [mul_le_mul_of_nonneg_right hE (show 0≤2*pinnedWeightDecayConstant C c*(W:ℝ)^636 by positivity)]
  constructor
  · intro ℓ r s hr a k hk hk' e T
    let d := openIntervalCutMargin ℓ s a.1
    have hAdj (x : Site W r) : OpenAdjacent (e a).1 (e x).1 ↔ OpenAdjacent a.1 x.1 :=
      openAdjacent_boxInterval_iff s hr a.1 x.1
    by_cases hd : 0<d
    · have hNoCut (v : RestrictionExterior e) : ¬OpenAdjacent (e a).1 v.val.1 := openInterval_no_cut_at_pin_of_pos s hr a hd v
      have hT : T = gaussianPinnedSampleRestrict OpenAdjacent e a hAdj hNoCut :=
        gaussianPinnedSampleRestrictNoise_eq_interior OpenAdjacent e a hAdj hNoCut
      rw [hT]
      exact (lintegral_openIntervalGaussianPinnedTraceWeight_sub_le_actualCuts hW z hz₁ s hr a hd k hk hk'
        hq hq₂ hC hc (hOpen r a) (hOpen ℓ (e a))).trans
        (ENNReal.ofReal_le_ofReal (pinnedWeightIntervalEnvelope_le hW hc C hk' d hd))
    · have hd' : openIntervalCutMargin ℓ s a.1=0 := by omega
      have hT : MeasurePreserving T (gaussianPinnedSampleLaw OpenAdjacent (e a) (openMatrixLaw W ℓ))
          (gaussianPinnedSampleLaw OpenAdjacent a (openMatrixLaw W r)) :=
        measurePreserving_gaussianPinnedSampleRestrictNoise OpenAdjacent _ _ e a (fun y ↦ (hAdj y).mpr)
          ⟨(continuous_id.matrix_submatrix e e).measurable,openMatrixLaw_map_boxInterval W s hr⟩
      simp only [hd',Nat.cast_zero,mul_zero,zero_div,Real.exp_zero,mul_one]
      refine (lintegral_abs_sub_le_of_nonneg_marginals T hT
        (gaussianPinnedSampleWeight OpenAdjacent z (e a) k) (gaussianPinnedSampleWeight OpenAdjacent z a k)
        (measurable_gaussianPinnedSampleWeight ..) (measurable_gaussianPinnedSampleWeight ..)
        (fun p ↦ gaussianPinnedSampleWeight_nonneg _ _ _ _ p)
        (fun p ↦ gaussianPinnedSampleWeight_nonneg _ _ _ _ p)
        (ENNReal.ofReal A) ?_ ?_).trans hBound₀
      · exact lintegral_openPinnedWeight_width_bound hW z hz₁ (e a) k hk hk' hq hq₂ hc (hOpen ℓ (e a))
      · exact lintegral_openPinnedWeight_width_bound hW z hz₁ a k hk hk' hq hq₂ hc (hOpen r a)
  · intro m r s hr hr' a k hk hk' e T
    let d := blockDistanceToIntervalEnds a.1
    have hAdj (x : Site W r) : Adjacent (e a).1 (e x).1 ↔ OpenAdjacent a.1 x.1 :=
      adjacent_boxInterval_iff s hr hr' a.1 x.1
    by_cases hd : 0<d
    · have hNoCut (v : RestrictionExterior e) : ¬Adjacent (e a).1 v.val.1 := fun hv ↦
        interior_not_intervalBoundary hd (adjacent_intervalExterior_boundary s hr a v hv)
      have hT : T = gaussianPinnedSampleRestrict Adjacent e a hAdj hNoCut :=
        gaussianPinnedSampleRestrictNoise_eq_interior Adjacent e a hAdj hNoCut
      rw [hT]
      exact (lintegral_ringIntervalGaussianPinnedTraceWeight_sub_le hW z hz₁ s hr hr' a hd k hk hk'
        hq hq₂ hC hc (hOpen r a) (hRing m (e a))).trans
        (ENNReal.ofReal_le_ofReal (pinnedWeightIntervalEnvelope_le hW hc C hk' d hd))
    · have hd' : blockDistanceToIntervalEnds a.1=0 := by omega
      have hT : MeasurePreserving T (gaussianPinnedSampleLaw Adjacent (e a) (matrixLaw W (m+3)))
          (gaussianPinnedSampleLaw OpenAdjacent a (openMatrixLaw W r)) :=
        measurePreserving_gaussianPinnedSampleRestrictNoise Adjacent _ _ e a (fun y ↦ (hAdj y).mpr)
          ⟨(continuous_id.matrix_submatrix e e).measurable,matrixLaw_map_boxInterval W s hr hr'⟩
      simp only [hd',Nat.cast_zero,mul_zero,zero_div,Real.exp_zero,mul_one]
      refine (lintegral_abs_sub_le_of_nonneg_marginals T hT
        (gaussianPinnedSampleWeight Adjacent z (e a) k) (gaussianPinnedSampleWeight OpenAdjacent z a k)
        (measurable_gaussianPinnedSampleWeight ..) (measurable_gaussianPinnedSampleWeight ..)
        (fun p ↦ gaussianPinnedSampleWeight_nonneg _ _ _ _ p)
        (fun p ↦ gaussianPinnedSampleWeight_nonneg _ _ _ _ p)
        (ENNReal.ofReal A) ?_ ?_).trans hBound₀
      · exact lintegral_ringPinnedWeight_width_bound hW z hz₁ (e a) k hk hk' hq hq₂ hc (hRing m (e a))
      · exact lintegral_openPinnedWeight_width_bound hW z hz₁ a k hk hk' hq hq₂ hc (hOpen r a)

end NHBandPoisson
