module

public import NHBandPoisson.RectangleSpectralCount

/-! An (L^1) estimate for the resolvent traces on the sides of a
rectangle controls the expected difference of eigenvalue counts. -/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ENNReal

namespace NHBandPoisson

private theorem abs_le_rectangleNormSum_of_boundaryIntegral_eq
    {a b c d s : ℝ} (hab : a≤b) (hcd : c≤d) {f : ℂ → ℂ}
    (h : rectangularBoundaryIntegral f a b c d= -(2*(Real.pi:ℂ)*Complex.I)*(s:ℂ)) :
    |s|≤(2*Real.pi)⁻¹*((∫ x in Icc a b, ‖f (horizontalRectSide c x)‖)+
      (∫ x in Icc a b, ‖f (horizontalRectSide d x)‖)+
      (∫ y in Icc c d, ‖f (verticalRectSide b y)‖)+
      (∫ y in Icc c d, ‖f (verticalRectSide a y)‖)) := by
  have hNorm : ‖rectangularBoundaryIntegral f a b c d‖=(2*Real.pi)*|s| := by
    rw [h,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    simp [Real.norm_of_nonneg Real.pi_pos.le]
  have hSides : ‖rectangularBoundaryIntegral f a b c d‖≤
      (∫ x in a..b, ‖f (horizontalRectSide c x)‖)+
      (∫ x in a..b, ‖f (horizontalRectSide d x)‖)+
      (∫ y in c..d, ‖f (verticalRectSide b y)‖)+
      (∫ y in c..d, ‖f (verticalRectSide a y)‖) := by
    unfold rectangularBoundaryIntegral
    apply (norm_sub_le _ _).trans (add_le_add _ _)
    · apply (norm_add_le _ _).trans (add_le_add _ _)
      · exact (norm_sub_le _ _).trans (add_le_add
          (intervalIntegral.norm_integral_le_integral_norm hab)
          (intervalIntegral.norm_integral_le_integral_norm hab))
      · rw [norm_mul,Complex.norm_I,one_mul]
        exact intervalIntegral.norm_integral_le_integral_norm hcd
    · rw [norm_mul,Complex.norm_I,one_mul]
      exact intervalIntegral.norm_integral_le_integral_norm hcd
  rw [hNorm] at hSides
  simp only [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hcd,
    ← integral_Icc_eq_integral_Ioc] at hSides
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ Real.two_pi_pos).mpr (by rwa [mul_comm])

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem lintegral_side_norm_le
    (μ : Measure Ω) [SFinite μ] {a b C : ℝ} (hab : a≤b) (hC : 0≤C)
    {f : Ω × ℂ → ℂ} (hf : Measurable f) {s : ℝ → ℂ} (hs : Measurable s)
    (hTrace : ∀ x∈Icc a b, (∫⁻ ω, ENNReal.ofReal ‖f (ω,s x)‖ ∂μ)≤ENNReal.ofReal C) :
    (∫⁻ ω, ∫⁻ x in Icc a b, ENNReal.ofReal ‖f (ω,s x)‖ ∂volume ∂μ)≤
      ENNReal.ofReal ((b-a)*C) := by
  have hJoint : Measurable (fun p : Ω × ℝ ↦ ENNReal.ofReal ‖f (p.1,s p.2)‖) :=
    ENNReal.measurable_ofReal.comp (hf.comp (measurable_fst.prodMk (hs.comp measurable_snd))).norm
  rw [lintegral_lintegral_swap hJoint.aemeasurable]
  calc
    _ ≤ ∫⁻ _ : ℝ in Icc a b, ENNReal.ofReal C ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using hTrace x hx
    _ = _ := by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,
        ← ENNReal.ofReal_mul hC,mul_comm]

theorem lintegral_ofReal_abs_le_of_rectangularBoundaryIntegral_eq
    (μ : Measure Ω) [SFinite μ] (f : Ω × ℂ → ℂ) (hf : Measurable f) (s : Ω → ℝ)
    {a b c d C : ℝ} (hab : a≤b) (hcd : c≤d) (hC : 0≤C)
    (hCount : ∀ᵐ ω ∂μ, ContinuousOn (fun z ↦ f (ω,z)) (planarRectangleBoundary a b c d) ∧
      rectangularBoundaryIntegral (fun z ↦ f (ω,z)) a b c d= -(2*(Real.pi:ℂ)*Complex.I)*(s ω:ℂ))
    (hTrace : ∀ z∈planarRectangleBoundary a b c d,
      (∫⁻ ω, ENNReal.ofReal ‖f (ω,z)‖ ∂μ)≤ENNReal.ofReal C) :
    (∫⁻ ω, ENNReal.ofReal |s ω| ∂μ)≤ENNReal.ofReal (((b-a)+(d-c))/Real.pi*C) := by
  let I (l r : ℝ) (g : ℝ → ℂ) (ω : Ω) :=
    ∫⁻ t in Icc l r, ENNReal.ofReal ‖f (ω,g t)‖ ∂volume
  let H (y : ℝ) := I a b (horizontalRectSide y)
  let V (x : ℝ) := I c d (verticalRectSide x)
  let p := (2*Real.pi)⁻¹
  have hp : 0≤p := inv_nonneg.mpr Real.two_pi_pos.le
  have hI {l r : ℝ} {g : ℝ → ℂ} (hg : Measurable g) : Measurable (I l r g) :=
    (ENNReal.measurable_ofReal.comp
      (hf.comp (measurable_fst.prodMk (hg.comp measurable_snd))).norm).lintegral_prod_right'
  have hH y : Measurable (H y) := hI (continuous_horizontalRectSide y).measurable
  have hV x : Measurable (V x) := hI (continuous_verticalRectSide x).measurable
  have hbndH y (hy : y=c ∨ y=d) : (∫⁻ ω, H y ω ∂μ)≤ENNReal.ofReal ((b-a)*C) :=
    lintegral_side_norm_le μ hab hC hf (continuous_horizontalRectSide y).measurable
      (fun _ hx ↦ hTrace _ (horizontalRectSide_mem_boundary hcd hx y hy))
  have hbndV x (hx : x=a ∨ x=b) : (∫⁻ ω, V x ω ∂μ)≤ENNReal.ofReal ((d-c)*C) :=
    lintegral_side_norm_le μ hcd hC hf (continuous_verticalRectSide x).measurable
      (fun _ hy ↦ hTrace _ (verticalRectSide_mem_boundary hab hy x hx))
  have hbc : 0≤(b-a)*C := mul_nonneg (sub_nonneg.mpr hab) hC
  have hdc : 0≤(d-c)*C := mul_nonneg (sub_nonneg.mpr hcd) hC
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal p*(H c ω+H d ω+V b ω+V a ω) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hCount] with ω hω
      have hnH y (hy : y=c ∨ y=d) :
          Integrable (fun t ↦ ‖f (ω,horizontalRectSide y t)‖) (volume.restrict (Icc a b)) :=
        (continuousOn_horizontalRectSide hω.1 hcd y hy).norm.integrableOn_compact isCompact_Icc
      have hnV x (hx : x=a ∨ x=b) :
          Integrable (fun t ↦ ‖f (ω,verticalRectSide x t)‖) (volume.restrict (Icc c d)) :=
        (continuousOn_verticalRectSide hω.1 hab x hx).norm.integrableOn_compact isCompact_Icc
      have hRealH y (hy : y=c ∨ y=d) :
          ENNReal.ofReal (∫ t in Icc a b, ‖f (ω,horizontalRectSide y t)‖)=H y ω :=
        ofReal_integral_eq_lintegral_ofReal (hnH y hy) (ae_of_all _ fun _ ↦ norm_nonneg _)
      have hRealV x (hx : x=a ∨ x=b) :
          ENNReal.ofReal (∫ t in Icc c d, ‖f (ω,verticalRectSide x t)‖)=V x ω :=
        ofReal_integral_eq_lintegral_ofReal (hnV x hx) (ae_of_all _ fun _ ↦ norm_nonneg _)
      have hPos (g : ℝ → ℂ) (l r : ℝ) :
          0≤(∫ t in Icc l r, ‖f (ω,g t)‖) := integral_nonneg (fun _ ↦ norm_nonneg _)
      refine (ENNReal.ofReal_le_ofReal (abs_le_rectangleNormSum_of_boundaryIntegral_eq hab hcd hω.2)).trans_eq ?_
      rw [ENNReal.ofReal_mul hp,ENNReal.ofReal_add
        (add_nonneg (add_nonneg (hPos (horizontalRectSide c) a b) (hPos (horizontalRectSide d) a b))
          (hPos (verticalRectSide b) c d)) (hPos (verticalRectSide a) c d),
        ENNReal.ofReal_add (add_nonneg (hPos (horizontalRectSide c) a b) (hPos (horizontalRectSide d) a b))
          (hPos (verticalRectSide b) c d),
        ENNReal.ofReal_add (hPos (horizontalRectSide c) a b) (hPos (horizontalRectSide d) a b),
        hRealH c (Or.inl rfl),hRealH d (Or.inr rfl),hRealV b (Or.inr rfl),hRealV a (Or.inl rfl)]
    _ ≤ ENNReal.ofReal p*(ENNReal.ofReal ((b-a)*C)+ENNReal.ofReal ((b-a)*C)+
        ENNReal.ofReal ((d-c)*C)+ENNReal.ofReal ((d-c)*C)) := by
      have hcd' : Measurable (fun ω ↦ H c ω+H d ω) := (hH c).add (hH d)
      have hs : Measurable (fun ω ↦ H c ω+H d ω+V b ω) := hcd'.add (hV b)
      have hs' : Measurable (fun ω ↦ H c ω+H d ω+V b ω+V a ω) := hs.add (hV a)
      rw [lintegral_const_mul _ hs',lintegral_add_left hs,
        lintegral_add_left hcd',lintegral_add_left (hH c)]
      apply mul_le_mul_right
      exact add_le_add
        (add_le_add (add_le_add (hbndH c (Or.inl rfl)) (hbndH d (Or.inr rfl))) (hbndV b (Or.inr rfl)))
        (hbndV a (Or.inl rfl))
    _ = _ := by
      rw [← ENNReal.ofReal_add hbc hbc,← ENNReal.ofReal_add (add_nonneg hbc hbc) hdc,
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg hbc hbc) hdc) hdc,← ENNReal.ofReal_mul hp]
      congr 1
      dsimp [p]
      field_simp [Real.pi_ne_zero]
      ring

theorem lintegral_abs_boxFamilyRectangleCount_sub_le_of_trace
    {I J : Type*} [Fintype I] [Fintype J] {W : ℕ}
    (μ : Measure Ω) [SFinite μ] (sizes : I → ℕ) (sizes' : J → ℕ)
    (A : ∀ i, Ω → BandMatrix W (sizes i)) (B : ∀ j, Ω → BandMatrix W (sizes' j))
    (hA : ∀ i, Measurable (A i)) (hB : ∀ j, Measurable (B j))
    {a b c d C : ℝ} (hab : a≤b) (hcd : c≤d) (hC : 0≤C)
    (hNoA : ∀ᵐ ω ∂μ, ∀ i j, orderedEigenvalues (A i ω) j∉planarRectangleBoundary a b c d)
    (hNoB : ∀ᵐ ω ∂μ, ∀ i j, orderedEigenvalues (B i ω) j∉planarRectangleBoundary a b c d)
    (hTrace : ∀ z∈planarRectangleBoundary a b c d,
      (∫⁻ ω, ENNReal.ofReal ‖boxFamilyResolventTrace sizes (fun i ↦ A i ω) z-
        boxFamilyResolventTrace sizes' (fun j ↦ B j ω) z‖ ∂μ)≤ENNReal.ofReal C) :
    (∫⁻ ω, ENNReal.ofReal
      |(boxFamilyEigenvalueCount sizes (fun i ↦ A i ω) (planarRectangle a b c d):ℝ)-
        (boxFamilyEigenvalueCount sizes' (fun j ↦ B j ω) (planarRectangle a b c d):ℝ)| ∂μ)≤
      ENNReal.ofReal (((b-a)+(d-c))/Real.pi*C) := by
  let F (p : Ω × ℂ) := boxFamilyResolventTrace sizes (fun i ↦ A i p.1) p.2
  let G (p : Ω × ℂ) := boxFamilyResolventTrace sizes' (fun j ↦ B j p.1) p.2
  let S := planarRectangle a b c d
  let u (ω : Ω) : ℝ := boxFamilyEigenvalueCount sizes (fun i ↦ A i ω) S
  let v (ω : Ω) : ℝ := boxFamilyEigenvalueCount sizes' (fun j ↦ B j ω) S
  let D (p : Ω × ℂ) := F p-G p
  have hD : Measurable D := (measurable_boxFamilyResolventTrace_joint sizes A hA).sub
    (measurable_boxFamilyResolventTrace_joint sizes' B hB)
  apply lintegral_ofReal_abs_le_of_rectangularBoundaryIntegral_eq μ D hD (fun ω ↦ u ω-v ω) hab hcd hC _ hTrace
  filter_upwards [hNoA,hNoB] with ω h₁ h₂
  have hF : ContinuousOn (fun z ↦ F (ω,z)) (planarRectangleBoundary a b c d) :=
    continuousOn_finsetSum _ fun i _ ↦ continuousOn_shiftedBandMatrix_inverse_trace (A i ω) (h₁ i)
  have hG : ContinuousOn (fun z ↦ G (ω,z)) (planarRectangleBoundary a b c d) :=
    continuousOn_finsetSum _ fun j _ ↦ continuousOn_shiftedBandMatrix_inverse_trace (B j ω) (h₂ j)
  refine ⟨hF.sub hG,?_⟩
  change rectangularBoundaryIntegral (fun z ↦ F (ω,z)-G (ω,z)) a b c d=_
  rw [rectangularBoundaryIntegral_sub hab hcd hF hG]
  unfold F G u v S
  rw [rectangularBoundaryIntegral_boxFamilyResolventTrace_eq_count _ _ hab hcd h₁,
    rectangularBoundaryIntegral_boxFamilyResolventTrace_eq_count _ _ hab hcd h₂,
    Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_natCast,mul_sub]

end NHBandPoisson
