module

public import NHBandPoisson.RowSpectralSliceContinuity

/-! The row average is the projector-weighted spectral law at every
prescribed eigenvalue. The unbounded projector mark is recovered
from its bounded restrictions. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

private theorem gammaAdjugateMark_eq_shift (R : Fin ℓ→Fin ℓ→Prop) [DecidableRel R]
    (z : ℂ) (A : BandMatrix W ℓ) :
    gammaAdjugateMark R A z=gammaAdjugateMark R (A-z • 1) 0 := by
  simp only [gammaAdjugateMark,zero_smul,sub_zero]

private theorem measurable_gammaAdjugateMark_at (R : Fin ℓ→Fin ℓ→Prop) [DecidableRel R] (z : ℂ) :
    Measurable (fun A : BandMatrix W ℓ ↦ gammaAdjugateMark R A z) := by
  let T (A : BandMatrix W ℓ) : ℂ × BandMatrix W ℓ := (z,A)
  have hT : Measurable T := measurable_const.prodMk measurable_id
  let B (p : ℂ × BandMatrix W ℓ) := gammaAdjugateMark R p.2 p.1
  have hB : Measurable B := measurable_gammaAdjugateMark R
  change Measurable (B ∘ T)
  exact hB.comp hT

set_option maxHeartbeats 1700000 in
private theorem pointwise_boxSigma_eq_adjugate_weighted_of_ae
    (R : Fin ℓ→Fin ℓ→Prop) [DecidableRel R] (hW : 0<W) (hℓ : 0<ℓ) (hR : ∀ b,R b b)
    (K : Kernel ℂ (BandMatrix W ℓ)) (d : ℂ→ℝ≥0∞)
    (hK : ∀ {F : BandMatrix W ℓ→ℝ≥0∞},Measurable F → (∀ A,F A≤1) →
      Continuous (fun z ↦ d z*(∫⁻ A,F (A-z • 1) ∂K z)))
    (hAE : ∀ᵐ z : ℂ ∂volume,
      boxSigma (fun p : Site W ℓ × Site W ℓ ↦ R p.1.1 p.2.1) z=
        d z • (K z).withDensity (fun A ↦ gammaAdjugateMark R A z))
    (z : ℂ) :
    boxSigma (fun p : Site W ℓ × Site W ℓ ↦ R p.1.1 p.2.1) z=
      d z • (K z).withDensity (fun A ↦ gammaAdjugateMark R A z) := by
  let P : BoxEntrySupport W ℓ := fun p ↦ R p.1.1 p.2.1
  have hP (j : Site W ℓ) : P (j,j) := hR j.1
  let γ (w : ℂ) (A : BandMatrix W ℓ) := gammaAdjugateMark R A w
  let J := γ 0
  have hγ (w : ℂ) : Measurable (γ w) := measurable_gammaAdjugateMark_at R w
  let μ (w : ℂ) := boxSigma P w
  let ν (w : ℂ) := d w • (K w).withDensity (γ w)
  change μ z=ν z
  ext S hS
  let T (B : BandMatrix W ℓ) := B+z • 1
  have hT : Measurable T := (continuous_id.add continuous_const).measurable
  let c (n : ℕ) : ℝ≥0∞ := ((n+1:ℕ):ℝ≥0∞)
  have hc₀ (n : ℕ) : c n≠0 := by simp [c]
  have hc₁ (n : ℕ) : c n≠⊤ := ENNReal.natCast_ne_top _
  let Sₙ (n : ℕ) := S ∩ {A | γ z A≤c n}
  have hSₙ (n : ℕ) : MeasurableSet (Sₙ n) := hS.inter (measurableSet_le (hγ z) measurable_const)
  have hMono : Monotone Sₙ := by
    intro n m hnm A hA
    have he : c n≤c m := by
      change ((n+1:ℕ):ℝ≥0∞)≤((m+1:ℕ):ℝ≥0∞)
      exact_mod_cast Nat.succ_le_succ hnm
    exact ⟨hA.1,hA.2.trans he⟩
  have hUnion : (⋃ n,Sₙ n)=S := by
    ext A
    constructor
    · intro hA
      obtain ⟨n,hn⟩ := mem_iUnion.mp hA
      exact hn.1
    · intro hA
      obtain ⟨n,hn⟩ := exists_nat_ge (γ z A).toReal
      refine mem_iUnion.mpr ⟨n, hA, ?_⟩
      have hfin : γ z A≠⊤ := ENNReal.ofReal_ne_top
      apply (ENNReal.toReal_le_toReal hfin (hc₁ n)).mp
      exact hn.trans (by simp only [c,ENNReal.toReal_natCast]; exact_mod_cast Nat.le_succ n)
  have hEqₙ (n : ℕ) : μ z (Sₙ n)=ν z (Sₙ n) := by
    let V := (T ⁻¹' S) ∩ {B | J B≤c n}
    have hV : MeasurableSet V := (hT hS).inter (measurableSet_le (hγ 0) measurable_const)
    let I : BandMatrix W ℓ→ℝ≥0∞ := V.indicator 1
    let F (B : BandMatrix W ℓ) := J B*I B
    let G (B : BandMatrix W ℓ) := (c n)⁻¹*F B
    have hI : Measurable I := measurable_const.indicator hV
    have hF : Measurable F := (hγ 0).mul hI
    have hG : Measurable G := hF.const_mul _
    have hIb (B : BandMatrix W ℓ) : I B≤1 := by
      by_cases hB : B∈V <;> simp [I,hB]
    have hGb (B : BandMatrix W ℓ) : G B≤1 := by
      by_cases hB : B∈V
      · have hJ : J B≤c n := hB.2
        change (c n)⁻¹*(J B*I B)≤1
        rw [show I B=1 from Set.indicator_of_mem hB _,mul_one,← ENNReal.inv_mul_cancel (hc₀ n) (hc₁ n)]
        exact mul_le_mul' le_rfl hJ
      · simp [G,F,I,hB]
    have hC₀ := continuous_lintegral_boxSigma_shift P hW hℓ hP hI hIb
    have hC₁ : Continuous (fun w ↦ d w*(∫⁻ A,F (A-w • 1) ∂K w)) := by
      have hScaled (w : ℂ) :
          c n*(d w*(∫⁻ A,G (A-w • 1) ∂K w))=d w*(∫⁻ A,F (A-w • 1) ∂K w) := by
        have hFw : Measurable (fun A : BandMatrix W ℓ ↦ F (A-w • 1)) :=
          hF.comp (continuous_id.sub continuous_const).measurable
        change c n*(d w*(∫⁻ A,(c n)⁻¹*F (A-w • 1) ∂K w))=_
        rw [lintegral_const_mul _ hFw]
        calc
          _ = (c n*(c n)⁻¹)*(d w*(∫⁻ A,F (A-w • 1) ∂K w)) := by ac_rfl
          _ = _ := by rw [ENNReal.mul_inv_cancel (hc₀ n) (hc₁ n),one_mul]
      have hC : Continuous (fun w ↦ c n*(d w*(∫⁻ A,G (A-w • 1) ∂K w))) :=
        (ENNReal.continuous_const_mul (hc₁ n)).comp (hK hG hGb)
      simpa only [hScaled] using hC
    have hTestR (w : ℂ) : (∫⁻ A,I (A-w • 1) ∂ν w)=d w*(∫⁻ A,F (A-w • 1) ∂K w) := by
      have hIw : Measurable (fun A : BandMatrix W ℓ ↦ I (A-w • 1)) :=
        hI.comp (continuous_id.sub continuous_const).measurable
      unfold ν
      rw [lintegral_smul_measure,smul_eq_mul,lintegral_withDensity_eq_lintegral_mul _ (hγ w) hIw]
      congr 1
      apply lintegral_congr
      intro A
      exact congrArg (fun t : ℝ≥0∞ ↦ t*I (A-w • 1)) (gammaAdjugateMark_eq_shift R w A)
    have hEq : (fun w ↦ ∫⁻ A,I (A-w • 1) ∂μ w)=ᵐ[(volume : Measure ℂ)]
        (fun w ↦ d w*(∫⁻ A,F (A-w • 1) ∂K w)) := by
      filter_upwards [hAE] with w hw
      have hw₀ : μ w=ν w := hw
      change (∫⁻ A,I (A-w • 1) ∂μ w)=d w*(∫⁻ A,F (A-w • 1) ∂K w)
      rw [hw₀]
      exact hTestR w
    have hTest := congrFun (Measure.eq_of_ae_eq hEq hC₀ hC₁) z
    have hIndicator (A : BandMatrix W ℓ) : I (A-z • 1)=(Sₙ n).indicator 1 A := by
      have he : T (A-z • 1)=A := sub_add_cancel ..
      have hJ : J (A-z • 1)=γ z A := (gammaAdjugateMark_eq_shift R z A).symm
      have hh : A-z • 1∈V ↔ A∈Sₙ n := by
        change (T (A-z • 1)∈S ∧ J (A-z • 1)≤c n) ↔ (A∈S ∧ γ z A≤c n)
        rw [he,hJ]
      by_cases hA : A∈Sₙ n
      · simp only [I,Set.indicator_of_mem (hh.mpr hA),Set.indicator_of_mem hA,Pi.one_apply]
      · simp only [I,Set.indicator_of_notMem (fun h ↦ hA (hh.mp h)),Set.indicator_of_notMem hA]
    rw [← hTestR z] at hTest
    simpa only [hIndicator,lintegral_indicator_one (hSₙ n)] using hTest
  calc
    μ z S = ⨆ n,μ z (Sₙ n) := by rw [← hMono.measure_iUnion,hUnion]
    _ = ⨆ n,ν z (Sₙ n) := by simp only [hEqₙ]
    _ = ν z S := by rw [← hMono.measure_iUnion,hUnion]

private theorem boxTotalSpectralMark_eq_adjugate_of_regular
    (R : Fin ℓ→Fin ℓ→Prop) [DecidableRel R] (hW : 0<W)
    (z : ℂ) {μ : Measure (BandMatrix W ℓ)}
    (hReg : ∀ᵐ A ∂μ,(z,A)∈boxSpectralRegularSet W ℓ) :
    (fun A ↦ boxTotalSpectralMark R A z)=ᵐ[μ] (fun A ↦ gammaAdjugateMark R A z) := by
  filter_upwards [hReg] with A hA
  exact boxTotalSpectralMark_eq_gammaAdjugateMark R hW A z hA.2.1
    (fun i ↦ (eval_principalMinor_charpoly_ne_zero_iff A i z).mp (hA.2.2 i))

/-- The periodic row-averaged measure is the full conditional matrix law
weighted by the spectral projector mark, at every fixed eigenvalue. -/
theorem ringSigma_eq_weighted_pointwiseKernel (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ) (z : ℂ) :
    boxSigma (fun p : Site W ℓ × Site W ℓ ↦ Adjacent p.1.1 p.2.1) z=
      finiteRingDensity W ℓ z • (ringPointwiseSpectralMatrixKernel i z).withDensity
        (fun A ↦ boxTotalSpectralMark Adjacent A z) := by
  have hMarks (w : ℂ) := withDensity_congr_ae
    (boxTotalSpectralMark_eq_adjugate_of_regular Adjacent hW w
      (ae_ringPointwiseSpectralMatrixKernel_regular hW hℓ i w))
  rw [hMarks z]
  refine pointwise_boxSigma_eq_adjugate_weighted_of_ae Adjacent hW (by omega)
    (fun _ ↦ Or.inl rfl) (ringPointwiseSpectralMatrixKernel i) (finiteRingDensity W ℓ)
    (continuous_ringPointwiseSpectralMatrixKernel_weightedShiftTest hW hℓ i) ?_ z
  filter_upwards [ae_ringSigma_eq_weighted_pointwiseKernel hW hℓ i] with w hw
  exact hw.trans (congrArg (fun μ : Measure (BandMatrix W ℓ) ↦ finiteRingDensity W ℓ w • μ) (hMarks w))

/-- The open-chain row-averaged measure satisfies the same exact weighted
identity on every spectral slice. -/
theorem openSigma_eq_weighted_pointwiseKernel (hW : 0<W) (hℓ : 0<ℓ) (i : Site W ℓ) (z : ℂ) :
    boxSigma (fun p : Site W ℓ × Site W ℓ ↦ OpenAdjacent p.1.1 p.2.1) z=
      finiteOpenDensity W ℓ z • (openPointwiseSpectralMatrixKernel i z).withDensity
        (fun A ↦ boxTotalSpectralMark OpenAdjacent A z) := by
  have hMarks (w : ℂ) := withDensity_congr_ae
    (boxTotalSpectralMark_eq_adjugate_of_regular OpenAdjacent hW w
      (ae_openPointwiseSpectralMatrixKernel_regular hW hℓ i w))
  rw [hMarks z]
  refine pointwise_boxSigma_eq_adjugate_weighted_of_ae OpenAdjacent hW hℓ
    (fun _ ↦ Or.inl rfl) (openPointwiseSpectralMatrixKernel i) (finiteOpenDensity W ℓ)
    (continuous_openPointwiseSpectralMatrixKernel_weightedShiftTest hW hℓ i) ?_ z
  filter_upwards [ae_openSigma_eq_weighted_pointwiseKernel hW hℓ i] with w hw
  exact hw.trans (congrArg (fun μ : Measure (BandMatrix W ℓ) ↦ finiteOpenDensity W ℓ w • μ) (hMarks w))

end NHBandPoisson
