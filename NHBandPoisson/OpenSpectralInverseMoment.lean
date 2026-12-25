module

public import NHBandPoisson.OpenRowMarkRemoval
public import NHBandPoisson.BoxUnmarkedSpectralDensity

/-! The inverse aggregate mark in the counting law is the second inverse
moment under the marked density of Proposition 5.1. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

set_option maxHeartbeats 1800000 in
theorem lintegral_openSpectralAggregateRowMark_inv (hW : 0<W) (hℓ : 0<ℓ) (z : ℂ) (r : ℝ) :
    (∫⁻ p in openSpectralDiskEvent (W := W) (ℓ := ℓ) z r,
      (openSpectralAggregateRowMark p)⁻¹ ∂openSpectralCountingLaw W ℓ) =
    ((W*ℓ:ℕ):ℝ≥0∞)*(∫⁻ x in ball z r,
      boxMarkedDensity (W := W) (ℓ := ℓ) (fun p ↦ OpenAdjacent p.1.1 p.2.1) (boxSpectralInversePowerMark OpenAdjacent 2) x) := by
  classical
  let μ := openMatrixLaw W ℓ
  let ν : Measure (Fin (Fintype.card (Site W ℓ))) := Measure.count
  let E := openSpectralDiskEvent (W := W) (ℓ := ℓ) z r
  let S := ball z r
  let P : BoxEntrySupport W ℓ := fun p ↦ OpenAdjacent p.1.1 p.2.1
  let F := E.indicator (fun p ↦ (openSpectralAggregateRowMark p)⁻¹)
  let I := boxSpectralInversePowerMark (W := W) (ℓ := ℓ) OpenAdjacent 2
  let J : ℂ → ℝ≥0∞ := S.indicator (fun _ ↦ 1)
  let H (p : ℂ × BandMatrix W ℓ) := I p*J p.1
  let n := ((W*ℓ:ℕ):ℝ≥0∞)
  let e (i : Site W ℓ) : OpenRowColumns i ↪ Site W ℓ := Function.Embedding.subtype _
  have hn : n≠0 := by simp [n,hW.ne',hℓ.ne']
  have hn' : n≠⊤ := ENNReal.natCast_ne_top _
  have hE : MeasurableSet E := by
    have hZ : Measurable (fun p : OpenSpectralSample W ℓ ↦ orderedEigenvalues p.1 p.2) :=
      measurable_from_prod_countable_left (fun j ↦ measurable_orderedEigenvalues.eval (a := j))
    exact hZ measurableSet_ball
  have hF : Measurable F := measurable_openSpectralAggregateRowMark.inv.indicator hE
  have hI : Measurable I := measurable_boxSpectralInversePowerMark _ _
  have hJ : Measurable J := measurable_const.indicator measurableSet_ball
  have hH : Measurable H := hI.mul (hJ.comp measurable_fst)
  have hG : Measurable (boxMarkedSpectralSum P H) :=
    measurable_const.mul (Finset.measurable_fun_sum _ (fun i _ ↦ measurable_boxRowMarkedSpectralSum P i hH))
  have hPoint : ∀ᵐ A ∂μ, (∫⁻ j, F (A,j) ∂ν)=n*boxMarkedSpectralSum P H A := by
    filter_upwards [ae_openCharpoly_separable (ℓ := ℓ) hW,
      ae_openCharpoly_coprime_principalMinors (ℓ := ℓ) hW] with A hSep hC
    change (∫⁻ j, F (A,j) ∂Measure.count)=_
    rw [lintegral_count,tsum_fintype]
    simp only [boxMarkedSpectralSum,boxRowMarkedSpectralSum,← mul_assoc,n]
    rw [ENNReal.mul_inv_cancel hn hn',one_mul,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    let w := orderedEigenvalues A j
    let M := boxTotalSpectralMark OpenAdjacent A w
    have hM : M≠0 := boxTotalSpectralMark_ne_zero_of_regular OpenAdjacent hW
      (fun _ ↦ Or.inl rfl) A w (⟨0,hℓ⟩,⟨0,hW⟩) (mem_boxSpectralRegularSet_orderedEigenvalues A hSep hC j)
    have hM' : M≠⊤ := boxTotalSpectralMark_ne_top OpenAdjacent A w
    change F (A,j)=(∑ i, gaussianRowSpectralMark W A w i (e i)*(M⁻¹^2*J w))
    rw [← Finset.sum_mul]
    change F (A,j)=M*(M⁻¹^2*J w)
    rw [pow_two,← mul_assoc,← mul_assoc,ENNReal.mul_inv_cancel hM hM',one_mul]
    by_cases hw : w∈S
    · have hmem : (A,j)∈E := hw
      simp only [F,J,indicator_of_mem hmem,indicator_of_mem hw,mul_one]
      rfl
    · have hmem : (A,j)∉E := hw
      simp only [F,J,indicator_of_notMem hmem,indicator_of_notMem hw,mul_zero]
  calc
    (∫⁻ p in E, (openSpectralAggregateRowMark p)⁻¹ ∂openSpectralCountingLaw W ℓ) =
        ∫⁻ A, ∫⁻ j, F (A,j) ∂ν ∂μ :=
      (lintegral_indicator hE _).symm.trans (lintegral_prod F hF.aemeasurable)
    _ = ∫⁻ A, n*boxMarkedSpectralSum P H A ∂μ := lintegral_congr_ae hPoint
    _ = n*(∫⁻ x, boxMarkedDensity P H x) := by
      rw [lintegral_const_mul _ hG,lintegral_openMarkedSpectralSum hW hH]
    _ = _ := by
      apply congrArg (fun t : ℝ≥0∞ ↦ n*t)
      rw [← lintegral_indicator measurableSet_ball]
      apply lintegral_congr
      intro x
      have hRows (i : Site W ℓ) : boxRowMarkedDensity P i H x = boxRowMarkedDensity P i I x*J x :=
        boxRowMarkedDensity_mul_spectralTest P i hI J hJ x μ (openMatrixLaw_eq_map_splitBoxRow W ℓ i)
      change boxMarkedDensity P H x = S.indicator (boxMarkedDensity P I) x
      unfold boxMarkedDensity
      simp only [hRows,← Finset.sum_mul,mul_assoc]
      by_cases hx : x∈S
      · simp only [J,indicator_of_mem hx,mul_one]
      · simp only [J,indicator_of_notMem hx,mul_zero]

end NHBandPoisson
