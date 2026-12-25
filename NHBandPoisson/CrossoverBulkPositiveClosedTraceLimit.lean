module

public import NHBandPoisson.CrossoverBulkPositiveCenteringTransfer
public import NHBandPoisson.CrossoverBulkPositiveGaussianTraceLimit

/-! Mean convergence of the complete positive quadratic trace on
the actual closed hierarchical frame law at a moving bulk energy. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology ComplexOrder

namespace NHBandPoisson

variable {k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "I" => (Fin (k+1)×Fin (k+1))

private theorem tendsto_integral_norm_sub_const_of_mean_approx
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (μ : ∀ n,Measure (Ω n))
    (f g : ∀ n,Ω n→ℂ) (c : ℂ)
    (hI : ∀ᶠ n in atTop,Integrable (fun x ↦ f n x-g n x) (μ n) ∧ Integrable (fun x ↦ g n x-c) (μ n))
    (hF : Tendsto (fun n ↦ ∫ x,‖f n x-g n x‖ ∂μ n) atTop (𝓝 0))
    (hG : Tendsto (fun n ↦ ∫ x,‖g n x-c‖ ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x,‖f n x-c‖ ∂μ n) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_ (by simpa using hF.add hG)
  filter_upwards [hI] with n hn
  have h (x : Ω n) : f n x-c=(f n x-g n x)+(g n x-c) := by ring
  have h₁ : Integrable (fun x ↦ f n x-c) (μ n) :=
    (hn.1.add hn.2).congr (ae_of_all _ fun x ↦ (h x).symm)
  rw [← integral_add hn.1.norm hn.2.norm]
  exact integral_mono h₁.norm (hn.1.norm.add hn.2.norm) fun x ↦
    (congrArg norm (h x)).le.trans (norm_add_le _ _)

set_option maxHeartbeats 10500000 in
theorem exists_integrable_and_tendsto_integral_norm_crossoverBulkPhysicalPositiveTrace_closedFrame
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ᶠ n in atTop,δ≤1-‖a n‖^2)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : Tendsto W atTop atTop)
    (hτ : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ))
    (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (‖a n‖^2) (W n)).PosDef) :
    let ν (n : ℕ) := ginibreFrameHierarchicalLaw (l n) (‖a n‖^2) (W n) (hK n) (k+1)
    ∃ C : ℂ,(∀ᶠ n in atTop,Integrable (fun z ↦ crossoverBulkPhysicalPositiveTrace (a n)
      (ginibreFrameCloseCoordinates z)) (ν n)) ∧
      Tendsto (fun n ↦ ∫ z,‖crossoverBulkPhysicalPositiveTrace (a n)
      (ginibreFrameCloseCoordinates z)-C‖ ∂ν n) atTop (𝓝 0) := by
  intro ν
  let q (n : ℕ) := ‖a n‖^2
  let w (n : ℕ) := crossoverScalarARWeight (q n) (l n+1)
  let μ (n : ℕ) := Measure.pi (fun _ : J[l n]×I ↦ gaussianReal 0 1)
  let ρ (n : ℕ) := crossoverHierarchicalFrameCoupling (l n) (q n) (W n) (k+1)
  let F (n : ℕ) (z : J[l n]×I→ℝ) := crossoverBulkPhysicalPositiveTrace (a n)
    (crossoverBulkPositiveGaussianReference (w n) (W n) z)
  let G (n : ℕ) (z : J[l n]×I→ℝ) := crossoverBulkPhysicalPositiveTrace (a n)
    (crossoverBulkPositiveGaussianReference (crossoverPinnedScalarFilter (l n+1) (w n)) (W n) z)
  have hGeom : ∀ᶠ n in atTop, δ≤1-‖a n‖^2 ∧ 3≤l n+1 ∧ 0<W n := by
    filter_upwards [hBulk,hl.eventually_ge_atTop 2,hW.eventually_gt_atTop 0] with n hn hln hWn
    exact ⟨hn,by omega,hWn⟩
  obtain ⟨C,hIG,hG⟩ := exists_tendsto_integral_norm_crossoverBulkPhysicalPositiveTrace_gaussianReference
    (k:=k) hδ hδ₁ a a₀ ha hA hBulk l hl W hW hτ
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : J[l n]×I ↦ gaussianReal 0 1))
  obtain ⟨D,hD,hCenter⟩ := exists_integrable_and_integral_norm_crossoverBulkPhysicalPositiveTrace_centering_le
    (k:=k) hδ hδ₁
  have hD' : ∀ᶠ n in atTop,Integrable (fun z ↦ F n z-G n z) (μ n) ∧
      (∫ z,‖F n z-G n z‖ ∂μ n)≤D*Real.sqrt ((W n)⁻¹)*Real.sqrt (((l n+1:ℕ):ℝ)/W n) :=
    hGeom.mono fun n hn ↦ hCenter (l n) hn.2.1 (a n) hn.1 hn.2.2
  have hDiff : Tendsto (fun n ↦ ∫ z,‖F n z-G n z‖ ∂μ n) atTop (𝓝 0) := by
    have hInv := Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp hW)
    have hRight := Real.continuous_sqrt.continuousAt.tendsto.comp hτ
    exact squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (hD'.mono fun _ hn ↦ hn.2)
      (by simpa only [Function.comp_apply,Real.sqrt_zero,zero_mul,mul_zero] using (hInv.const_mul D).mul hRight)
  have hIF : ∀ᶠ n in atTop,Integrable (fun z ↦ F n z-C) (μ n) := by
    filter_upwards [hD',hIG] with n hn hg
    exact (hn.1.add (hg.sub (integrable_const C))).congr (ae_of_all _ fun x ↦ by
      change F n x-G n x+(G n x-C)=F n x-C
      ring)
  have hF : Tendsto (fun n ↦ ∫ z,‖F n z-C‖ ∂μ n) atTop (𝓝 0) :=
    tendsto_integral_norm_sub_const_of_mean_approx μ F G C
      ((hD'.and hIG).mono fun _ h ↦ ⟨h.1.1,h.2.sub (integrable_const C)⟩) hDiff hG
  let L (n : ℕ) (z : (Fin (l n)→X)×(J[l n]→X)) := crossoverBulkPhysicalPositiveTrace (a n)
    (ginibreFrameCloseCoordinates z.1)
  let R (n : ℕ) (z : (Fin (l n)→X)×(J[l n]→X)) := crossoverBulkPhysicalPositiveTrace (a n) z.2
  have hIMap : ∀ᶠ n in atTop,Integrable (fun z ↦ R n z-C) (ρ n) := by
    filter_upwards [hGeom,hIF] with n hn hI
    have hP : Measurable (fun x : J[l n]→X ↦ crossoverBulkPhysicalPositiveTrace (a n) x-C) :=
      (continuous_crossoverBulkPhysicalPositiveTrace (a n)
        (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le (l n) (a n) hδ hn.1).1).measurable.sub_const _
    have hRef := measurable_crossoverBulkPositiveGaussianReference (k:=k) (l:=l n) (w n) (W n)
    have hSnd : (ρ n).map Prod.snd=(μ n).map (crossoverBulkPositiveGaussianReference (w n) (W n)) :=
      map_snd_crossoverHierarchicalFrameCoupling_eq_crossoverBulkPositiveGaussianReference
        (sq_nonneg _) hδ hδ₁ (by linarith only [hn.1]) hn.2.2 (by omega)
    apply (integrable_map_measure hP.aestronglyMeasurable measurable_snd.aemeasurable).mp
    rw [hSnd]
    exact (integrable_map_measure hP.aestronglyMeasurable hRef.aemeasurable).mpr hI
  have hR : Tendsto (fun n ↦ ∫ z,‖R n z-C‖ ∂ρ n) atTop (𝓝 0) := by
    refine hF.congr' ?_
    filter_upwards [hGeom] with n hn
    let P (x : J[l n]→X) := ‖crossoverBulkPhysicalPositiveTrace (a n) x-C‖
    have hP : Measurable P := ((continuous_crossoverBulkPhysicalPositiveTrace (a n)
      (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le (l n) (a n) hδ hn.1).1).measurable.sub_const _).norm
    have hRef := measurable_crossoverBulkPositiveGaussianReference (k:=k) (l:=l n) (w n) (W n)
    have hSnd : (ρ n).map Prod.snd=(μ n).map (crossoverBulkPositiveGaussianReference (w n) (W n)) :=
      map_snd_crossoverHierarchicalFrameCoupling_eq_crossoverBulkPositiveGaussianReference
        (sq_nonneg _) hδ hδ₁ (by linarith only [hn.1]) hn.2.2 (by omega)
    calc
      _ = ∫ x,P x ∂(μ n).map (crossoverBulkPositiveGaussianReference (w n) (W n)) :=
        (integral_map hRef.aemeasurable hP.aestronglyMeasurable).symm
      _ = ∫ x,P x ∂(ρ n).map Prod.snd := by rw [hSnd]
      _ = _ := integral_map measurable_snd.aemeasurable hP.aestronglyMeasurable
  have hClose := tendsto_integral_norm_sub_crossoverBulkPhysicalPositiveTrace_frameCoupling (k:=k) hδ hδ₁
    a hBulk l hl W hW hτ
  have hL := tendsto_integral_norm_sub_const_of_mean_approx ρ L R C
    (hClose.1.and hIMap) hClose.2 hR
  have hInt : ∀ᶠ n in atTop,Integrable (fun z ↦ crossoverBulkPhysicalPositiveTrace (a n)
      (ginibreFrameCloseCoordinates z)) (ν n) := by
    filter_upwards [hClose.1,hIMap,hGeom] with n hCloseI hRefI hn
    let P (x : Fin (l n)→X) := crossoverBulkPhysicalPositiveTrace (a n) (ginibreFrameCloseCoordinates x)
    have hP : Measurable P := (continuous_crossoverBulkPhysicalPositiveTrace (a n)
      (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le (l n) (a n) hδ hn.1).1).measurable.comp
        measurable_ginibreFrameCloseCoordinates
    let : IsProbabilityMeasure (ρ n) :=
      isProbabilityMeasure_crossoverHierarchicalFrameCoupling (l n) (q n) (W n) (hK n) (k+1)
    have hCI : Integrable (fun z ↦ L n z-R n z) (ρ n) := hCloseI
    have hρ : Integrable (fun z ↦ L n z) (ρ n) := ((hCI.add hRefI).add (integrable_const C)).congr
      (ae_of_all _ fun z ↦ by
        change L n z-R n z+(R n z-C)+C=L n z
        ring)
    change Integrable P (ν n)
    have hMap : (ρ n).map Prod.fst=ν n := map_fst_crossoverHierarchicalFrameCoupling _ _ _ (hK n) _
    rw [← hMap]
    exact (integrable_map_measure hP.aestronglyMeasurable measurable_fst.aemeasurable).mpr hρ
  refine ⟨C,hInt,hL.congr' ?_⟩
  filter_upwards [hGeom] with n hn
  let P (x : Fin (l n)→X) := ‖crossoverBulkPhysicalPositiveTrace (a n) (ginibreFrameCloseCoordinates x)-C‖
  have hP : Measurable P := ((continuous_crossoverBulkPhysicalPositiveTrace (a n)
    (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le (l n) (a n) hδ hn.1).1).measurable.comp
    measurable_ginibreFrameCloseCoordinates |>.sub_const C).norm
  calc
    _ = ∫ x,P x ∂(ρ n).map Prod.fst := (integral_map measurable_fst.aemeasurable hP.aestronglyMeasurable).symm
    _ = _ := by rw [map_fst_crossoverHierarchicalFrameCoupling _ _ _ (hK n)]

set_option maxHeartbeats 10500000 in
theorem exists_tendsto_integral_norm_crossoverBulkPhysicalPositiveTrace_closedFrame
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ᶠ n in atTop,δ≤1-‖a n‖^2)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : Tendsto W atTop atTop)
    (hτ : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ))
    (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (‖a n‖^2) (W n)).PosDef) :
    let ν (n : ℕ) := ginibreFrameHierarchicalLaw (l n) (‖a n‖^2) (W n) (hK n) (k+1)
    ∃ C : ℂ,Tendsto (fun n ↦ ∫ z,‖crossoverBulkPhysicalPositiveTrace (a n)
      (ginibreFrameCloseCoordinates z)-C‖ ∂ν n) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := exists_integrable_and_tendsto_integral_norm_crossoverBulkPhysicalPositiveTrace_closedFrame
    (k:=k) hδ hδ₁ a a₀ ha hA hBulk l hl W hW hτ hK
  exact ⟨C,h⟩

end NHBandPoisson
