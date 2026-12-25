module

public import NHBandPoisson.OpenMarkedCompanionDensity
public import NHBandPoisson.OpenPathCompanionEstimate

/-! The integrated resampling estimate controls the marked row intensity
on the mesoscopic disk in the proof of Lemma 5.2. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

set_option maxHeartbeats 2200000 in
theorem lintegral_expectedOpenPencilCompanionCountAt (i : Site W ℓ) (r : ℝ)
    (μ : Measure ℂ) [SFinite μ] :
    let e : OpenRowColumns i ↪ Site W ℓ := Function.Embedding.subtype _
    (∫⁻ z, expectedOpenPencilCompanionCountAt i z r ∂μ) =
      ∫⁻ A, ∫⁻ y, (∫⁻ z, (bandPencilCompanionCount A i (embeddedGaussianRow e y) z r:ℝ≥0∞) ∂μ)
        ∂Measure.pi (fun _ : OpenRowColumns i ↦ entryLaw W) ∂openMatrixLaw W ℓ := by
  intro e
  let ρ := openMatrixLaw W ℓ
  let ν := Measure.pi (fun _ : OpenRowColumns i ↦ entryLaw W)
  let H := BandMatrix W ℓ × (OpenRowColumns i → ℂ)
  let T (p : ℂ × H) : (BandMatrix W ℓ × BandVector W ℓ) × ℂ :=
    ((p.2.1,embeddedGaussianRow e p.2.2),p.1)
  let F (z : ℂ) (p : H) : ℝ≥0∞ :=
    bandPencilCompanionCount p.1 i (embeddedGaussianRow e p.2) z r
  have hT : Measurable T :=
    (measurable_snd.fst.prodMk ((measurable_embeddedGaussianRow e).comp measurable_snd.snd)).prodMk measurable_fst
  have hF : Measurable (Function.uncurry F) := by
    let G (p : (BandMatrix W ℓ × BandVector W ℓ) × ℂ) := bandPencilCompanionCount p.1.1 i p.1.2 p.2 r
    have hG : Measurable G := measurable_bandPencilCompanionCount i r
    change Measurable (fun p ↦ ((G ∘ T) p:ℝ≥0∞))
    exact (Measurable.of_discrete (f := fun k : ℕ ↦ (k:ℝ≥0∞))).comp (hG.comp hT)
  have hSection (z : ℂ) : Measurable (F z) := by
    let q (p : H) : ℂ × H := (z,p)
    have hq : Measurable q := measurable_prodMk_left
    change Measurable ((Function.uncurry F) ∘ q)
    exact hF.comp hq
  let G (p : H) := ∫⁻ z, F z p ∂μ
  have hZ : Measurable G := Measurable.lintegral_prod_left (μ := μ) (f := F) hF
  calc
    (∫⁻ z, expectedOpenPencilCompanionCountAt i z r ∂μ) =
        ∫⁻ z, ∫⁻ p, F z p ∂ρ.prod ν ∂μ := by
      apply lintegral_congr
      intro z
      exact (lintegral_prod (μ := ρ) (ν := ν) (F z) (hSection z).aemeasurable).symm
    _ = ∫⁻ p, G p ∂ρ.prod ν :=
      lintegral_lintegral_swap (μ := μ) (ν := ρ.prod ν) (f := F) hF.aemeasurable
    _ = _ := lintegral_prod (μ := ρ) (ν := ν) G hZ.aemeasurable

theorem exists_openRowMarkedCompanion_regionIntegral_le {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ C>0, ∃ K>0, ∀ W ℓ : ℕ, 0<W → ∀ (i : Site W ℓ) (c : ℂ) {R r : ℝ},
      0<r → 8*r≤R → ball c (4*R)⊆bulk δ → ∀ B : ℝ≥0∞,
      (∀ w∈ball c (4*R), finiteOpenDensity W ℓ w≤B) →
      (∫⁻ x in ball c (2*R),
        boxRowMarkedDensity (fun p ↦ OpenAdjacent p.1.1 p.2.1) i (eigenvalueCompanionMark r) x) ≤
      ENNReal.ofReal C*(ENNReal.ofReal (r/R)*
        (ENNReal.ofReal (K*Real.log (2*((W*ℓ:ℕ):ℝ)))*volume (ball c (4*R)))+
        ENNReal.ofReal (r*R)*(((W*ℓ:ℕ):ℝ≥0∞)*B*volume (ball c (4*R)))) := by
  obtain ⟨C,hC,K,hK,h⟩ := exists_openPencilCompanionCount_expectation_le hδ hδ'
  refine ⟨(4/Real.pi)*C, mul_pos (div_pos (by norm_num) Real.pi_pos) hC,K,hK,?_⟩
  intro W ℓ hW i c R r hr hR hBulk B hB
  let μ := (volume : Measure ℂ).restrict (ball c (2*R))
  have hDom := ae_restrict_of_ae (s := ball c (2*R)) (ae_openRowMarkedCompanionDensity_le hW i r)
  refine (lintegral_mono_ae hDom).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_expectedOpenPencilCompanionCountAt,
    ENNReal.ofReal_mul (div_nonneg (by norm_num) Real.pi_pos.le),mul_assoc]
  exact mul_le_mul_of_nonneg_left (h W ℓ hW i c hr hR hBulk B hB) zero_le

end NHBandPoisson
