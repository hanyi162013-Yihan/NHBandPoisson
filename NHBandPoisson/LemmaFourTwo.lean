module

public import NHBandPoisson.BandMarkedPairVariationReal
public import NHBandPoisson.RingDensityLocalVariation

/-! The periodic one-point estimate and the marked ordered-pair
estimate, with the latter stated in the original spectral coordinates. -/

@[expose] public section

open MeasureTheory Metric
open scoped ENNReal

namespace NHBandPoisson

def pairGapToSpectrum : ℂ × ℂ ≃ᵐ ℂ × ℂ where
  toFun p := (p.1,p.1+p.2)
  invFun p := (p.1,p.2-p.1)
  left_inv p := by simp [add_comm p.1]
  right_inv p := by simp
  measurable_toFun := measurable_fst.prodMk (measurable_fst.add measurable_snd)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst)

private theorem measurePreserving_pairGapToSpectrum :
    MeasurePreserving pairGapToSpectrum ((volume : Measure ℂ).prod volume) ((volume : Measure ℂ).prod volume) :=
  measurePreserving_prod_add volume volume

private theorem map_pairGapToSpectrum_withDensity {D : ℂ × ℂ → ℝ≥0∞} (hD : Measurable D) :
    (((volume : Measure ℂ).prod volume).withDensity D).map pairGapToSpectrum =
      ((volume : Measure ℂ).prod volume).withDensity (D ∘ pairGapToSpectrum.symm) := by
  let e := pairGapToSpectrum
  ext S hS
  have hpre := e.measurable hS
  have hD' := hD.comp e.symm.measurable
  have hF : Measurable (S.indicator (D ∘ e.symm)) := hD'.indicator hS
  rw [Measure.map_apply e.measurable hS,withDensity_apply _ hpre,withDensity_apply _ hS,
    ← lintegral_indicator hpre,← lintegral_indicator hS]
  rw [← measurePreserving_pairGapToSpectrum.lintegral_comp hF]
  apply lintegral_congr
  intro p
  change (e ⁻¹' S).indicator D p=S.indicator (D ∘ e.symm) (e p)
  by_cases h : e p∈S
  · rw [Set.indicator_of_mem (show p∈e ⁻¹' S from h),Set.indicator_of_mem h]
    simp only [Function.comp_apply,MeasurableEquiv.symm_apply_apply]
  · rw [Set.indicator_of_notMem (show p∉e ⁻¹' S from h),Set.indicator_of_notMem h]

variable {W ℓ : ℕ}

noncomputable def bandRowOrderedPairMeasure (Spt : BandPairSupport ℓ) (i : Site W ℓ) :
    Measure (ℂ × ℂ) :=
  (bandRowPairGapMeasure Spt i).map pairGapToSpectrum

theorem lintegral_bandRowOrderedPairMeasure (Spt : BandPairSupport ℓ) (i : Site W ℓ)
    {F : ℂ × ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p,F p ∂bandRowOrderedPairMeasure Spt i)=
      ∫⁻ A,∑ j : PairEigenLabel W ℓ,∑ k : PairEigenLabel W ℓ,
        bandRowPairGapWeight Spt i j A*(if j=k then 0 else F (orderedEigenvalues A j,orderedEigenvalues A k))
        ∂bandPairMatrixLaw Spt W := by
  rw [bandRowOrderedPairMeasure,lintegral_map hF pairGapToSpectrum.measurable]
  change (∫⁻ p,(F ∘ pairGapToSpectrum) p ∂bandRowPairGapMeasure Spt i)=_
  rw [lintegral_bandRowPairGapMeasure Spt i (hF.comp pairGapToSpectrum.measurable)]
  have h (u v : ℂ) : pairGapToSpectrum (u,v-u)=(u,v) := by
    change (u,u+(v-u))=(u,v)
    congr 1
    ring
  simp only [Function.comp_apply,pairGapPoint,h]

/-- The periodic marked pair estimate in Lemma 4.2. For almost every
gap, the density is finite at every center and the two comparisons
hold on the microscopic scale. -/
theorem exists_ringMarkedPairVariation :
    ∃ C>0, ∀ W ℓ : ℕ, 0<W → 4≤ℓ → ∀ a : Site W ℓ,
      ∃ D : ℂ × ℂ → ℝ≥0∞, Measurable D ∧
        bandRowOrderedPairMeasure (.ring ℓ) a=((volume : Measure ℂ).prod volume).withDensity D ∧
        ∀ᵐ g : ℂ ∂volume, (∀ z,D (z,z+g)≠⊤) ∧ ∀ z : ℂ, ∀ R>0, ((W*ℓ:ℕ):ℝ)*R^2≤4 →
          ∀ ζ : ℂ, ‖ζ‖≤R/2 →
          let M := (∫⁻ x in ball z R,D (x,x+g)).toReal
          (D (z,z+g)).toReal≤(C/R^2)*M ∧
            |(D (z+ζ,(z+ζ)+g)).toReal-(D (z,z+g)).toReal|≤124*(‖ζ‖/R)*(C/R^2)*M := by
  obtain ⟨C,hC,hPair⟩ := exists_bandMarkedPairVariation
  refine ⟨C,hC,?_⟩
  intro W ℓ hW hℓ a
  obtain ⟨f,hf,hLaw,hVar⟩ := hPair W ℓ hW (.ring ℓ) (bandPairRegularLaw_ring hW hℓ) a
  let D := f ∘ pairGapToSpectrum.symm
  refine ⟨D,hf.comp pairGapToSpectrum.symm.measurable,?_,?_⟩
  · unfold bandRowOrderedPairMeasure
    rw [hLaw,map_pairGapToSpectrum_withDensity hf]
  filter_upwards [hVar] with g hg
  have hEq (z : ℂ) : D (z,z+g)=f (z,g) := by
    change f (z,z+g-z)=_
    rw [add_sub_cancel_left]
  simpa only [hEq] using hg

end NHBandPoisson
