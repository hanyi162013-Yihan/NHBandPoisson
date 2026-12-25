module

public import CrossoverArcPoissonShiftedFullRingEndpoint
public import NHBandPoisson.CrossoverCountTransportWeakLimit
public import NHBandPoisson.CrossoverCountTransportClosed
public import NHBandPoisson.CrossoverCountMomentConvergence
public import NHBandPoisson.CrossoverFullRingSpectralCounts

/-! The shifted Poisson comparison passes to a fixed-time count limit
using weak convergence of the full-ring count laws. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 2200000 in
theorem exists_eventually_crossoverArcPoissonEndpoint_of_shifted_limit
    {I : Type*} [Fintype I] (a₁ a₂ b₁ b₂ : I→ℝ)
    (ha : ∀ i,a₁ i≤a₂ i) (hb : ∀ i,b₁ i≤b₂ i)
    {D : I→Set ℂ} (hEq : ∀ i,D i=planarClosedRectangle (a₁ i) (a₂ i) (b₁ i) (b₂ i))
    (hDis : Pairwise (fun i j ↦ Disjoint (D i) (D j))) (hVol : 0<volume.real (⋃ i,D i))
    {d : ℝ} (hd : 0<d) (hDiam : ∀ u∈⋃ i,D i,∀ v∈⋃ i,D i,‖v-u‖≤d) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ T : ℝ in atTop, 3≤T ∧
      let q := ⌈1/((Real.log T/T^2)^(1/3:ℝ))⌉₊
      ∀ (l k : ℕ→ℕ), Tendsto l atTop atTop → Tendsto k atTop atTop →
        (∀ n,3≤l n+1) → Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 (2*T/3)) →
        ∀ (μ : ℕ→ProbabilityMeasure (I→ℕ)) (ν : ProbabilityMeasure (I→ℕ)),
          Tendsto μ atTop (𝓝 ν) →
          (∀ᶠ n in atTop,(μ n : Measure (I→ℕ))=
            crossoverFullRingShiftedCountLaw (W:=1+k n) (crossoverArcLatticePartition (l n+1) q)
              (crossoverArcIntervalMicroscopicScale (l n) (k n):ℂ) (T^10) D) →
          ∀ {B : ℝ}, 0≤B →
            (∀ n,(∫⁻ v,ENNReal.ofReal ((crossoverCountVectorSize v)^2) ∂(μ n : Measure (I→ℕ)))≤ENNReal.ofReal B) →
            (∫⁻ v,ENNReal.ofReal ((crossoverCountVectorSize v)^2) ∂(ν : Measure (I→ℕ)))≤ENNReal.ofReal B →
            let rate i := (volume (D i)/ENNReal.ofReal Real.pi).toNNReal
            ∃ Γ : Measure ((I→ℕ)×(I→ℕ)),
              Γ.map Prod.fst=(ν : Measure (I→ℕ)) ∧
              Γ.map Prod.snd=poissonCountVectorLaw rate ∧
              (∫⁻ p,crossoverCountTransportCost p ∂Γ)≤
                ENNReal.ofReal (C*crossoverPoissonEndpointRate T) := by
  obtain ⟨C,hC,hShifted⟩ := exists_eventually_crossoverArcPoissonShiftedFullRingEndpoint
    a₁ a₂ b₁ b₂ ha hb hEq hDis hVol hd hDiam
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [hShifted] with T hT
  refine ⟨hT.1,?_⟩
  intro q l k hl hk hLen hRatio μ ν hWeak hLaws B hB hμ hν rate
  have hShift := hT.2 l k hl hk hLen hRatio
  have hCouple : ∀ᶠ n in atTop,∃ Γ : Measure ((I→ℕ)×(I→ℕ)),
      Γ.map Prod.fst=(μ n : Measure (I→ℕ)) ∧ Γ.map Prod.snd=poissonCountVectorLaw rate ∧
      (∫⁻ p,crossoverCountTransportCost p ∂Γ)≤ENNReal.ofReal (C*crossoverPoissonEndpointRate T) := by
    filter_upwards [hLaws,hShift] with n hn hΓ
    obtain ⟨Γ,hL,hR,hCost⟩ := hΓ
    exact ⟨Γ,hn ▸ hL,hR,hCost⟩
  have hRate : 0<crossoverPoissonEndpointRate T := by
    have hT₀ : 0<T := by linarith only [hT.1]
    have hLog : 0<Real.log T := Real.log_pos (by linarith only [hT.1])
    unfold crossoverPoissonEndpointRate
    positivity
  obtain ⟨Γ,hL,hR,hBound⟩ := exists_crossoverCountTransport_from_weak_limit μ ν
    (poissonCountVectorLaw rate) hWeak hB hμ hν hCouple hRate
  refine ⟨Γ,hL,hR,hBound.trans_eq ?_⟩
  rw [← ENNReal.ofReal_add (mul_nonneg hC hRate.le) hRate.le,add_mul,one_mul]

set_option maxHeartbeats 2200000 in
theorem exists_eventually_crossoverArcPoissonEndpoint_of_weak_shifted_limit
    {I : Type*} [Fintype I] (a₁ a₂ b₁ b₂ : I → ℝ)
    (ha : ∀ i, a₁ i ≤ a₂ i) (hb : ∀ i, b₁ i ≤ b₂ i)
    {D : I → Set ℂ} (hEq : ∀ i, D i = planarClosedRectangle (a₁ i) (a₂ i) (b₁ i) (b₂ i))
    (hDis : Pairwise (fun i j ↦ Disjoint (D i) (D j))) (hVol : 0 < volume.real (⋃ i, D i))
    {d : ℝ} (hd : 0 < d) (hDiam : ∀ u ∈ ⋃ i, D i, ∀ v ∈ ⋃ i, D i, ‖v - u‖ ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, 3 ≤ T ∧
      let q := ⌈1 / ((Real.log T / T ^ 2) ^ (1 / 3 : ℝ))⌉₊
      ∀ (l k : ℕ → ℕ), Tendsto l atTop atTop → Tendsto k atTop atTop →
        (∀ n, 3 ≤ l n + 1) → Tendsto (fun n ↦ (l n + 1 : ℝ) / (k n + 1)) atTop (𝓝 (2 * T / 3)) →
        ∀ (μ : ℕ → ProbabilityMeasure (I → ℕ)) (ν : ProbabilityMeasure (I → ℕ)),
          Tendsto μ atTop (𝓝 ν) →
          (∀ᶠ n in atTop, (μ n : Measure (I → ℕ)) =
            crossoverFullRingShiftedCountLaw (W := 1 + k n) (crossoverArcLatticePartition (l n + 1) q)
              (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ) (T ^ 10) D) →
            let rate i := (volume (D i) / ENNReal.ofReal Real.pi).toNNReal
            ∃ Γ : Measure ((I → ℕ) × (I → ℕ)),
              Γ.map Prod.fst = (ν : Measure (I → ℕ)) ∧ Γ.map Prod.snd = poissonCountVectorLaw rate ∧
              (∫⁻ p, crossoverCountTransportCost p ∂Γ) ≤
                ENNReal.ofReal (C * crossoverPoissonEndpointRate T) := by
  obtain ⟨C, hC, hShifted⟩ := exists_eventually_crossoverArcPoissonShiftedFullRingEndpoint
    a₁ a₂ b₁ b₂ ha hb hEq hDis hVol hd hDiam
  refine ⟨C, hC, ?_⟩
  filter_upwards [hShifted] with T hT
  refine ⟨hT.1, ?_⟩
  intro q l k hl hk hLen hRatio μ ν hWeak hLaws rate
  let ρ : ProbabilityMeasure (I → ℕ) := ⟨poissonCountVectorLaw rate, inferInstance⟩
  apply exists_crossoverCountTransport_of_tendsto μ ν ρ hWeak
  filter_upwards [hLaws, hT.2 l k hl hk hLen hRatio] with n hn hΓ
  obtain ⟨Γ, hL, hR, hCost⟩ := hΓ
  exact ⟨Γ, hn ▸ hL, hR, hCost⟩

set_option maxHeartbeats 3500000 in
theorem exists_eventually_crossoverArcPoissonEndpoint_of_common_factorial_intensity_limits
    {I : Type*} [Fintype I] (a₁ a₂ b₁ b₂ : I → ℝ)
    (ha : ∀ i, a₁ i ≤ a₂ i) (hb : ∀ i, b₁ i ≤ b₂ i)
    {D : I → Set ℂ} (hEq : ∀ i, D i = planarClosedRectangle (a₁ i) (a₂ i) (b₁ i) (b₂ i))
    (hDis : Pairwise (fun i j ↦ Disjoint (D i) (D j))) (hVol : 0 < volume.real (⋃ i, D i))
    {d : ℝ} (hd : 0 < d) (hDiam : ∀ u ∈ ⋃ i, D i, ∀ v ∈ ⋃ i, D i, ‖v - u‖ ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, 3 ≤ T ∧
      let q := ⌈1 / ((Real.log T / T ^ 2) ^ (1 / 3 : ℝ))⌉₊
      ∀ (l k : ℕ → ℕ), Tendsto l atTop atTop → Tendsto k atTop atTop →
        (∀ n, 3 ≤ l n + 1) → Tendsto (fun n ↦ (l n + 1 : ℝ) / (k n + 1)) atTop (𝓝 (2 * T / 3)) →
        let ε (n : ℕ) := crossoverArcIntervalMicroscopicScale (l n) (k n)
        let P (n : ℕ) := matrixLaw (1 + k n) (l n + 1)
        let U (n : ℕ) := scaledBandWindowCountVectorLaw (P n) (ε n)⁻¹ 0 D
        let B₀ (n : ℕ) := crossoverArcLatticePartition (l n + 1) q
        let S (n : ℕ) := crossoverFullRingShiftedCountLaw (W := 1 + k n) (B₀ n) (ε n : ℂ) (T ^ 10) D
        let ρ := Measure.pi (fun _ : Fin q ↦ crossoverArcUniformDiskShift (T ^ 10))
        let addShift (n : ℕ) (t : Fin q → ℂ) (X : BandMatrix (1 + k n) (l n + 1)) :=
          X + Matrix.diagonal (fun i : Site (1 + k n) (l n + 1) ↦
            (ε n : ℂ) * crossoverArcShiftProfile (B₀ n) t i.1)
        ∀ {α H : ℝ}, 0 < α → 0 ≤ H →
          (∀ n, (∫⁻ x, ENNReal.ofReal (Real.exp (α * crossoverCountVectorSize x)) ∂U n) ≤ ENNReal.ofReal H) →
          (∀ n, (∫⁻ x, ENNReal.ofReal (Real.exp (α * crossoverCountVectorSize x)) ∂S n) ≤ ENNReal.ofReal H) →
          ∀ F : (I → ℕ) → ℝ≥0∞, (∀ p, F p ≠ ⊤) →
          (∀ p, Tendsto (fun n ↦ bandSpectralFactorialIntensity (P n) (∑ i, p i) (ε n)⁻¹ 0
            (crossoverWindowFactorialTest p D)) atTop (𝓝 (F p))) →
          (∀ p, Tendsto (fun n ↦ ∫⁻ t, bandSpectralFactorialIntensity ((P n).map (addShift n t))
            (∑ i, p i) (ε n)⁻¹ 0 (crossoverWindowFactorialTest p D) ∂ρ) atTop (𝓝 (F p))) →
          let rate i := (volume (D i) / ENNReal.ofReal Real.pi).toNNReal
          ∃ ν : ProbabilityMeasure (I → ℕ),
            (∃ μ : ℕ → ProbabilityMeasure (I → ℕ), (∀ n, (μ n : Measure (I → ℕ)) = U n) ∧
              Tendsto μ atTop (𝓝 ν)) ∧
            ∃ Γ : Measure ((I → ℕ) × (I → ℕ)), Γ.map Prod.fst = (ν : Measure (I → ℕ)) ∧
              Γ.map Prod.snd = poissonCountVectorLaw rate ∧
              (∫⁻ p, crossoverCountTransportCost p ∂Γ) ≤ ENNReal.ofReal (C * crossoverPoissonEndpointRate T) := by
  obtain ⟨C, hC, hEnd⟩ := exists_eventually_crossoverArcPoissonEndpoint_of_weak_shifted_limit
    a₁ a₂ b₁ b₂ ha hb hEq hDis hVol hd hDiam
  refine ⟨C, hC, ?_⟩
  filter_upwards [hEnd] with T hT
  refine ⟨hT.1, ?_⟩
  intro q l k hl hk hLen hRatio ε P U B₀ S ρ addShift α H hα hH hUexp hSexp F hFin hUF hSF rate
  have hD (i : I) : IsCompact (D i) := by
    rw [hEq i]
    exact isCompact_Icc.reProdIm isCompact_Icc
  have hD₀ (i : I) : MeasurableSet (D i) := (hD i).measurableSet
  have hr : 0 < T ^ 10 := by
    have h := hT.1
    positivity
  have hε (n : ℕ) : ε n ≠ 0 := by
    change (Real.sqrt ((l n + 1 : ℝ) * (k n + 1 : ℝ)))⁻¹ ≠ 0
    exact (by positivity : 0 < (Real.sqrt ((l n + 1 : ℝ) * (k n + 1 : ℝ)))⁻¹).ne'
  let μ₁ (n : ℕ) : ProbabilityMeasure (I → ℕ) :=
    ⟨U n, isProbabilityMeasure_scaledBandWindowCountVectorLaw (P n) (ε n)⁻¹ 0 hD₀⟩
  let μ₂ (n : ℕ) : ProbabilityMeasure (I → ℕ) :=
    ⟨S n, isProbabilityMeasure_crossoverFullRingShiftedCountLaw (B₀ n) (ε n : ℂ) hr D hD⟩
  have hMoments (χ : ℕ → ProbabilityMeasure (I → ℕ))
      (hχ : ∀ n, (∫⁻ x, ENNReal.ofReal (Real.exp (α * crossoverCountVectorSize x)) ∂(χ n : Measure (I → ℕ)))
        ≤ ENNReal.ofReal H)
      (hFac : ∀ p, Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (crossoverMixedCountFactorial p x) ∂(χ n : Measure (I → ℕ)))
        atTop (𝓝 (F p))) (p : I → ℕ) :
      Tendsto (fun n ↦ ∫ x, crossoverMixedCountFactorial p x ∂(χ n : Measure (I → ℕ))) atTop (𝓝 (F p).toReal) := by
    have hCon := (ENNReal.tendsto_toReal (hFin p)).comp (hFac p)
    refine hCon.congr fun n ↦ ?_
    have hExp : Integrable (fun x : I → ℕ ↦ Real.exp (α * crossoverCountVectorSize x)) (χ n : Measure (I → ℕ)) :=
      (lintegral_ofReal_ne_top_iff_integrable Measurable.of_discrete.aestronglyMeasurable
        (ae_of_all _ fun x ↦ Real.exp_nonneg _)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hχ n))
    have hNonneg (x : I → ℕ) : 0 ≤ crossoverMixedCountFactorial p x := Finset.prod_nonneg fun _ _ ↦ by positivity
    have hInt := integrable_crossoverMixedCountFactorial_of_exp _ hα hExp p
    rw [Function.comp_apply, ← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hNonneg),
      ENNReal.toReal_ofReal (integral_nonneg hNonneg)]
  have h₁ (p : I → ℕ) : Tendsto (fun n ↦ ∫ x, crossoverMixedCountFactorial p x ∂(μ₁ n : Measure (I → ℕ)))
      atTop (𝓝 (F p).toReal) := by
    apply hMoments μ₁ hUexp _ p
    intro p'
    exact (hUF p').congr fun n ↦ (lintegral_scaledBandWindowCountVectorLaw_mixedFactorial
      (P n) (ε n)⁻¹ 0 p' D hD₀ hDis).symm
  have h₂ (p : I → ℕ) : Tendsto (fun n ↦ ∫ x, crossoverMixedCountFactorial p x ∂(μ₂ n : Measure (I → ℕ)))
      atTop (𝓝 (F p).toReal) := by
    apply hMoments μ₂ hSexp _ p
    intro p'
    exact (hSF p').congr fun n ↦ (lintegral_crossoverFullRingShiftedCountLaw_mixedFactorial_eq_spectralMixture
      (W := 1 + k n) (by omega) (B₀ n) (hε n) hr D hD hDis p').symm
  obtain ⟨ν, hL₁, hL₂⟩ := exists_common_crossoverCountLimit_of_factorialMomentLimits
    μ₁ μ₂ hα hH hUexp hSexp (fun p ↦ (F p).toReal) h₁ h₂
  have hPois := hT.2 l k hl hk hLen hRatio μ₂ ν hL₂ (Eventually.of_forall fun _ ↦ rfl)
  exact ⟨ν, ⟨μ₁, fun _ ↦ rfl, hL₁⟩, hPois⟩

end NHBandPoisson
