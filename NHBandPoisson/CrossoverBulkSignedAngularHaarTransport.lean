module

public import NHBandPoisson.CrossoverBulkAngularHaarRestriction
public import NHBandPoisson.CrossoverBulkHardAngularSchurTail
public import NHBandPoisson.GinibreRetainedAngularCutoffFactor
public import NHBandPoisson.CrossoverBulkOrbitalPrefactor
public import NHBandPoisson.CrossoverBulkOrbitalSourceNormalization

/-! Finite transport of the complex ordinary angular factor from
closed Haar increments to the hard spectral heat reference. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "V[" k "," l "]" => J[l]×(F[k]×F[k])→ℝ
local notation "Y[" k "," l "]" => J[l]→G[k]

theorem ae_ginibreClosedHaarIncrementMeasure_product_one (k l : ℕ) :
    ∀ᵐ y ∂ginibreClosedHaarIncrementMeasure (k+1) l,ginibreOrderedFinProduct y=1 := by
  unfold ginibreClosedHaarIncrementMeasure
  change ∀ᵐ y ∂(Measure.pi (fun _ : Fin l ↦ complexUnitaryHaar F[k])).map ginibreClosedIncrements,
    ginibreOrderedFinProduct y ∈ ({1}:Set G[k])
  rw [ae_map_iff (measurable_ginibreClosedIncrements l).aemeasurable
    ((measurable_ginibreOrderedFinProduct (l+1)) (measurableSet_singleton 1))]
  exact .of_forall fun x ↦ by
    change ginibreOrderedFinProduct (ginibreClosedIncrements x)=1
    rw [ginibreClosedIncrements,ginibreOrderedFinProduct_snoc,mul_inv_cancel]

def ginibreRingOrdinaryAngularPhase {k l : ℕ} (W : ℝ) (p : ℕ) (q : ℝ) (Y : Y[k,l]) : ℂ :=
  ginibreRingOrdinaryAngularFactor W p q Y/(‖ginibreRingOrdinaryAngularFactor W p q Y‖:ℂ)

theorem measurable_ginibreRingOrdinaryAngularPhase {k l : ℕ} (W : ℝ) (p : ℕ) (q : ℝ) :
    Measurable (ginibreRingOrdinaryAngularPhase (k:=k) (l:=l) W p q) := by
  have h : Measurable (ginibreRingOrdinaryAngularFactor (k:=k+1) (l:=l) W p q) :=
    measurable_ginibreRingOrdinaryAngularFactor W p q
  exact h.div (Complex.continuous_ofReal.measurable.comp h.norm)

set_option maxHeartbeats 5500000 in
theorem CrossoverBulkCompactChartData.exists_signedHardHaarWeightData
    {k : ℕ} {l p : ℕ→ℕ} {t q : ℕ→ℝ} {ε qMax : ℝ}
    {ζ : G[k]→M[k]} {Z : ∀ n,Y[k,l n]→V[k,l n]}
    (hChart : CrossoverBulkCompactChartData (k+1) l q ε ζ Z) (hε : 0<ε)
    (hζ : Measurable ζ) (hZ : ∀ n,Measurable (Z n))
    (hq₀ : 0≤qMax) (hq₁ : qMax<1) (hq : ∀ n,q n∈Icc (0:ℝ) qMax)
    (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hL : ∀ᶠ n in atTop,3≤l n+1) {RMax : ℝ} (hRMax : 0<RMax) :
    ∃ R b₀ : ℝ,0<R ∧ R≤RMax ∧ 0<b₀ ∧ b₀≤ε ∧
    ∀ b>0,b≤b₀ → ∀ᶠ n in atTop,
      let W := (k+1)+p n
      let E := @ginibreProductExponential (k+1) J[l n] _
      let A := crossoverBulkPhysicalAngularChart k (l n) (q n) R b
      let μ := ginibreClosedHaarIncrementMeasure (k+1) (l n)
      let ν := (ginibreSpectralHeatBridge (k+1) (t n) (l n)).withDensity
        (crossoverBulkHardAngularLikelihood b (t n) (W:ℝ) (q n) ζ (Z n))
      let c := crossoverBulkRetainedAngularCoefficient (k+1) (l n) (q n) (t n)
      let B (u : G[k]) (y : Y[k,l n]) := ginibreRingOrdinaryAngularFactor (W:ℝ) (p n) (q n)
        (ginibreClosedHeightReadout u y)
      MeasurableSet A ∧ c≠0 ∧ c≠⊤ ∧
      ∃ D : Y[k,l n]→ℝ≥0∞,Measurable D ∧ (∀ y∉A,D y=0) ∧
        (∀ y∈A,ginibreOrderedFinProduct y=1 → ∀ u,D y=ENNReal.ofReal ‖B u y‖ ∧ B u y≠0) ∧
        μ.withDensity D=c • ν.map (E ∘ Z n) ∧
        (∀ᵐ y ∂ν,E (Z n y)∈A ∧ Z n y∈ginibreCyclicTransferDomain (k:=k+1) (J:=J[l n]) R ∧
          ginibreOrderedFinProduct (E (Z n y))=1 ∧ ∀ u,
          ginibreRingOrdinaryAngularPhase (W:ℝ) (p n) (q n) (ginibreClosedHeightReadout u (E (Z n y)))=
            compactPhaseCharacter 1
              (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W:ℝ) (q n)
                (ginibreCyclicCoordinateMatrix (Z n y))).im) := by
  obtain ⟨Rmax,hMax,hPhase⟩ := exists_bulkOrbitalAngularPhase_split (k+1)
  let W₀ (n : ℕ) := ((k+1+p n:ℕ):ℝ)
  obtain ⟨R,b₀,hR,hRmax,hb₀,hbε,h⟩ := hChart.exists_hardCutoffHaarTransport (W:=W₀)
    hε hζ hZ hq₀ hq₁ hq ht ht₀ (lt_min hMax hRMax)
  refine ⟨R,b₀,hR,hRmax.trans (min_le_right _ _),hb₀,hbε,?_⟩
  intro b hb hb'
  filter_upwards [h b hb hb',hL] with n hn hLn
  intro W E A μ ν C₀ B
  obtain ⟨hA,hIn,hSmall,D,hD,hDoff,hDon,hMap⟩ := hn
  have hRPhase : R≤Rmax := hRmax.trans (min_le_left _ _)
  have hOn (y : Y[k,l n]) (hy : y∈A) (hc : ginibreOrderedFinProduct y=1) :
      ∀ u,D y=ENNReal.ofReal ‖B u y‖ ∧ B u y≠0 := by
    intro u
    obtain ⟨v,⟨hv,hv'⟩,rfl⟩ := hy
    let ξ := ginibreCyclicCoordinateMatrix v
    have hExp := hPhase (n:=p n) hLn (q n) u ξ (isHermitian_ginibreCyclicCoordinateMatrix v)
      (fun i ↦ (hv i).trans hRPhase) hc
    let w := ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W:ℝ) (q n) ξ
    have he : B u (E v)=Complex.exp w :=
      hExp.trans (complexExp_eq_re_mul_compactPhaseCharacter w).symm
    refine ⟨?_,he.symm ▸ Complex.exp_ne_zero w⟩
    rw [he,Complex.norm_exp]
    exact hDon v hv hv'
  have hClose : ∀ᵐ y ∂μ,ginibreOrderedFinProduct y=1 :=
    ae_ginibreClosedHaarIncrementMeasure_product_one k (l n)
  have hMap₀ : μ.withDensity D=
      crossoverBulkRetainedAngularCoefficient (k+1) (l n) (q n) (t n) • ν.map (E ∘ Z n) := hMap
  have hC₀ : C₀≠0 := by
    have hT : 0<(l n+1:ℝ)*t n := mul_pos (by positivity) (ht n)
    have hD₀ : 0<crossoverCompactCyclicLinearJacobian (k+1) (l n) (q n) *
        (ginibreHeatGaussianPrefactor (k+1) (t n))^(l n+1) :=
      mul_pos (crossoverCompactCyclicLinearJacobian_pos (hq n).1 ((hq n).2.trans_lt hq₁))
        (pow_pos (ginibreHeatGaussianPrefactor_pos _ _ (ht n)) _)
    unfold C₀ crossoverBulkRetainedAngularCoefficient
    exact mul_ne_zero ((ginibreSpectralHeatKernel_one_pos _ hT).ne')
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr hD₀)).ne'
  have hM : Measurable (E ∘ Z n) := continuous_ginibreProductExponential.measurable.comp (hZ n)
  have hClosed : ∀ᵐ y ∂ν,ginibreOrderedFinProduct (E (Z n y))=1 := by
    let C := {v : Y[k,l n] | ginibreOrderedFinProduct v=1}
    have hC : MeasurableSet C :=
      (measurable_ginibreOrderedFinProduct (l n+1)) (measurableSet_singleton 1)
    have h₀ : ∀ᵐ y ∂μ.withDensity D,y∈C := (withDensity_absolutelyContinuous μ D).ae_le hClose
    rw [hMap₀] at h₀
    have h₁ : ∀ᵐ y ∂ν.map (E ∘ Z n),y∈C :=
      (Measure.absolutelyContinuous_smul hC₀).ae_le h₀
    exact (ae_map_iff hM.aemeasurable hC).mp h₁
  have hCF : C₀≠⊤ := ENNReal.mul_ne_top
    (ginibreSpectralHeatKernel_ne_top _ _ _) ENNReal.ofReal_ne_top
  refine ⟨hA,hC₀,hCF,D,hD,hDoff,hOn,hMap₀,?_⟩
  filter_upwards [hIn,hSmall,hClosed] with y hAy hy hy'
  refine ⟨hAy,hy,hy',?_⟩
  intro u
  let ξ := ginibreCyclicCoordinateMatrix (Z n y)
  let ψ := ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W:ℝ) (q n) ξ
  have hExp := hPhase (n:=p n) hLn (q n) u ξ (isHermitian_ginibreCyclicCoordinateMatrix (Z n y))
    (fun i ↦ (hy i).trans hRPhase) hy'
  have he : B u (E (Z n y))=Complex.exp ψ :=
    hExp.trans (complexExp_eq_re_mul_compactPhaseCharacter ψ).symm
  change B u (E (Z n y))/(‖B u (E (Z n y))‖:ℂ)=_
  rw [he,Complex.norm_exp,complexExp_eq_re_mul_compactPhaseCharacter,mul_comm,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]

set_option maxHeartbeats 5500000 in
theorem CrossoverBulkCompactChartData.exists_signedHardHaarTransport
    {k : ℕ} {l p : ℕ→ℕ} {t q : ℕ→ℝ} {ε qMax : ℝ}
    {ζ : G[k]→M[k]} {Z : ∀ n,Y[k,l n]→V[k,l n]}
    (hChart : CrossoverBulkCompactChartData (k+1) l q ε ζ Z) (hε : 0<ε)
    (hζ : Measurable ζ) (hZ : ∀ n,Measurable (Z n))
    (hq₀ : 0≤qMax) (hq₁ : qMax<1) (hq : ∀ n,q n∈Icc (0:ℝ) qMax)
    (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hL : ∀ᶠ n in atTop,3≤l n+1) :
    ∃ R b₀ : ℝ,0<R ∧ 0<b₀ ∧ b₀≤ε ∧
    ∀ b>0,b≤b₀ → ∀ᶠ n in atTop,
      let W := (k+1)+p n
      let E := @ginibreProductExponential (k+1) J[l n] _
      let A := crossoverBulkPhysicalAngularChart k (l n) (q n) R b
      let μ := ginibreClosedHaarIncrementMeasure (k+1) (l n)
      let ν := (ginibreSpectralHeatBridge (k+1) (t n) (l n)).withDensity
        (crossoverBulkHardAngularLikelihood b (t n) (W:ℝ) (q n) ζ (Z n))
      MeasurableSet A ∧
      ∀ (u : G[k]) (f : Y[k,l n]→ℂ),Measurable f →
      (∫ y in A,ginibreRingOrdinaryAngularFactor (W:ℝ) (p n) (q n)
          (ginibreClosedHeightReadout u y)*f y ∂μ)=
        (crossoverBulkRetainedAngularCoefficient (k+1) (l n) (q n) (t n)).toReal •
          (∫ y,compactPhaseCharacter 1
            (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W:ℝ) (q n)
              (ginibreCyclicCoordinateMatrix (Z n y))).im*f (E (Z n y)) ∂ν) := by
  obtain ⟨R,b₀,hR,_,hb₀,hbε,h⟩ :=
    hChart.exists_signedHardHaarWeightData hε hζ hZ hq₀ hq₁ hq ht ht₀ hL zero_lt_one
  refine ⟨R,b₀,hR,hb₀,hbε,?_⟩
  intro b hb hb'
  filter_upwards [h b hb hb'] with n hn
  intro W E A μ ν
  obtain ⟨hA,_,_,D,hD,hDoff,hOn,hMap,hPhase⟩ := hn
  refine ⟨hA,?_⟩
  intro u f hF
  let B (y : Y[k,l n]) := ginibreRingOrdinaryAngularFactor (W:ℝ) (p n) (q n)
    (ginibreClosedHeightReadout u y)
  let P (y : Y[k,l n]) := ginibreRingOrdinaryAngularPhase (W:ℝ) (p n) (q n)
    (ginibreClosedHeightReadout u y)
  let G (y : Y[k,l n]) := P y*f y
  have hY : Measurable (ginibreClosedHeightReadout u : Y[k,l n]→Y[k,l n]) :=
    (measurable_ginibreClosedHeightReadout (l n)).comp (measurable_const.prodMk measurable_id)
  have hP : Measurable P := (measurable_ginibreRingOrdinaryAngularPhase _ _ _).comp hY
  have hG : Measurable G := hP.mul hF
  have hClose : ∀ᵐ y ∂μ,ginibreOrderedFinProduct y=1 :=
    ae_ginibreClosedHaarIncrementMeasure_product_one k (l n)
  have hFin : ∀ᵐ y ∂μ,D y<⊤ := hClose.mono (fun y hy ↦ by
    by_cases h : y∈A
    · rw [(hOn y h hy u).1]; exact ENNReal.ofReal_lt_top
    · rw [hDoff y h]; exact ENNReal.zero_lt_top)
  have hRep : (∫ y in A,B y*f y ∂μ)=∫ y,G y ∂μ.withDensity D := by
    rw [← integral_indicator hA,integral_withDensity_eq_integral_toReal_smul hD hFin G]
    apply integral_congr_ae
    filter_upwards [hClose] with y hy
    by_cases h : y∈A
    · obtain ⟨he,hn⟩ := hOn y h hy u
      rw [indicator_of_mem h,he,ENNReal.toReal_ofReal (norm_nonneg _),Complex.real_smul]
      change B y*f y=(‖B y‖:ℂ)*(B y/(‖B y‖:ℂ)*f y)
      have hNe : (‖B y‖:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn)
      rw [← mul_assoc,mul_div_cancel₀ _ hNe]
    · rw [indicator_of_notMem h,hDoff y h,ENNReal.toReal_zero,zero_smul]
  have hM : Measurable (E ∘ Z n) := continuous_ginibreProductExponential.measurable.comp (hZ n)
  rw [hRep,hMap,integral_smul_measure,integral_map_of_stronglyMeasurable hM hG.stronglyMeasurable]
  congr 1
  apply integral_congr_ae
  filter_upwards [hPhase] with y hy
  change P (E (Z n y))*f (E (Z n y))=_
  rw [show P (E (Z n y))=_ from hy.2.2.2 u]

end NHBandPoisson
