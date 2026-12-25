module

public import NHBandPoisson.OriginProfileConcentration

/-! The finite periodic density at zero converges to the circular-law
density in the subexponential-length regime of Proposition 4.6. -/

@[expose] public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace NHBandPoisson

variable {W ℓ : ℕ} {ι : Type*}

private theorem measurable_originRingWeightedIntegrand (hℓ : 0<ℓ) (i : Site W ℓ)
    {F : BandVector W ℓ → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun y : PinnedFreeCoordinates i ↦
      ringFiberBaseWeight i (y,0)*expectedInvariantJacobian 0 (ringFiberVector i y)*F (ringFiberVector i y)) :=
  (measurable_originRingJacobianFactor hℓ i).mul (hF.comp (measurable_ringFiberVector i))

private theorem two_mul_originRingKacRiceDensity_le (hℓ : 0<ℓ) (i : Site W ℓ) :
    (2:ℝ≥0∞)*ringKacRiceDensity i 0≤
      originRingWeightedDensity i (fun v ↦ ENNReal.ofReal (Real.exp (maxRingLogMassIncrement v)))+
      originRingWeightedDensity i (fun v ↦ ENNReal.ofReal (Real.exp (-maxRingLogMassIncrement v))) := by
  rw [← originRingWeightedDensity_one]
  unfold originRingWeightedDensity
  simp only [mul_one]
  let B (y : PinnedFreeCoordinates i) := ringFiberBaseWeight i (y,0)*
    expectedInvariantJacobian 0 (ringFiberVector i y)
  let M (y : PinnedFreeCoordinates i) := maxRingLogMassIncrement (ringFiberVector i y)
  let P (y : PinnedFreeCoordinates i) := B y*ENNReal.ofReal (Real.exp (M y))
  let N (y : PinnedFreeCoordinates i) := B y*ENNReal.ofReal (Real.exp (-M y))
  let μ := (volume : Measure (PinnedFreeCoordinates i)).restrict (pinnedFreeDomain i)
  have hB : Measurable B := by
    simpa only [B,mul_one] using
      (measurable_originRingWeightedIntegrand hℓ i (measurable_const (a := (1:ℝ≥0∞))))
  have hP : Measurable P := measurable_originRingWeightedIntegrand hℓ i
    (ENNReal.measurable_ofReal.comp measurable_maxRingLogMassIncrement.exp)
  change 2*(∫⁻ y,B y ∂μ)≤(∫⁻ y,P y ∂μ)+(∫⁻ y,N y ∂μ)
  rw [← lintegral_const_mul _ hB,← lintegral_add_left hP]
  apply lintegral_mono
  intro y
  have hEx : (2:ℝ)≤Real.exp (M y)+Real.exp (-M y) := by
    linarith only [Real.add_one_le_exp (M y),Real.add_one_le_exp (-M y)]
  have h₂ : (2:ℝ≥0∞)≤ENNReal.ofReal (Real.exp (M y))+ENNReal.ofReal (Real.exp (-M y)) := by
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _),← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hEx
  change (2:ℝ≥0∞)*B y≤B y*ENNReal.ofReal (Real.exp (M y))+B y*ENNReal.ofReal (Real.exp (-M y))
  rw [mul_comm (2:ℝ≥0∞),← mul_add]
  exact mul_le_mul' le_rfl h₂

theorem tendsto_finiteRingDensity_at_zero_of_logSize (n k : ι → ℕ) {l : Filter ι}
    (hW : Tendsto (fun a ↦ n a+2) l atTop) (hL : ∀ᶠ a in l,4≤k a+1)
    (hLog : Tendsto (fun a ↦ Real.log ((((n a+2)*(k a+1):ℕ):ℝ))/((n a+2:ℕ):ℝ)) l (𝓝 0)) :
    Tendsto (fun a ↦ (finiteRingDensity (n a+2) (k a+1) 0).toReal) l (𝓝 (1/Real.pi)) := by
  rw [Metric.tendsto_nhds]
  intro r hr
  let ε := r*Real.pi/6
  have hε : 0<ε := by unfold ε; positivity
  filter_upwards [hL,eventually_originRingWeightedDensity_exp_le n k hW hL hLog hε] with a hLen hExp
  let W := n a+2
  let L := k a+1
  let i : Site W L := (0,0)
  let D := ringKacRiceDensity i 0
  let P := originRingWeightedDensity i (fun v ↦ ENNReal.ofReal (Real.exp (maxRingLogMassIncrement v)))
  let M := originRingWeightedDensity i (fun v ↦ ENNReal.ofReal (Real.exp (-maxRingLogMassIncrement v)))
  let c : ℝ := 1/Real.pi
  have hWp : 0<W := by unfold W; omega
  have hLp : 0<L := by unfold L; omega
  have hi : firstBandSite hWp hLp=i := rfl
  have hCmp := originRingWeightedDensity_compare hWp hLen hLp
  rw [hi] at hCmp
  have hDT : D≠⊤ := originRingKacRiceDensity_ne_top (n a) (k a) hLen
  have hPT : P≠⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDT) hExp
  have hMT : M≠⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hCmp.2.1
  have hP : P.toReal≤(1+ε)*D.toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDT) hExp
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at h
    exact h
  have hc : 0≤c := by unfold c; positivity
  have hCP : c≤P.toReal := by
    have h : (ENNReal.ofReal c).toReal≤P.toReal := ENNReal.toReal_mono hPT hCmp.2.2
    rwa [ENNReal.toReal_ofReal hc] at h
  have hMC : M.toReal≤c := by
    have h : M.toReal≤(ENNReal.ofReal c).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hCmp.2.1
    rwa [ENNReal.toReal_ofReal hc] at h
  have hSum : 2*D.toReal≤P.toReal+M.toReal := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hPT,hMT⟩) (two_mul_originRingKacRiceDensity_le hLp i)
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_add hPT hMT] using h
  have hD : (finiteRingDensity W L 0).toReal=D.toReal :=
    congrFun (finiteRingDensity_toReal_eq_ringKacRiceDensity hWp hLen i) 0
  change dist (finiteRingDensity W L 0).toReal c<r
  rw [hD,Real.dist_eq]
  have hBound : D.toReal≤3/Real.pi := hD ▸ finiteRingDensity_at_zero_le hWp hLen
  calc
    |D.toReal-c| ≤ ε*D.toReal := abs_le.mpr ⟨by linarith only [hP,hCP],by linarith only [hP,hSum,hMC]⟩
    _ ≤ ε*(3/Real.pi) := mul_le_mul_of_nonneg_left hBound hε.le
    _ = r/2 := by unfold ε; field_simp [Real.pi_ne_zero]; ring
    _ < r := by linarith

end NHBandPoisson
