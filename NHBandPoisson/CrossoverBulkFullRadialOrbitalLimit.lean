module

public import NHBandPoisson.CrossoverBulkOrbitalChartLimit
public import NHBandPoisson.CrossoverBulkOrbitalRadialLimit

/-! The exact bulk orbital limit is unchanged by restoring the full
Wishart radial measure while the angular and positive charts are retained. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)
local notation "Y[" l "]" => J[l]→G
local notation "R[" l "]" => J[l]→M
local notation "V[" l "]" => J[l]×(F×F)→ℝ
local notation "C[" l "]" => Fin l→HermitianMatrixCoordinates (k+1)
local notation "E[" l "]" => R[l]×(Y[l]×C[l])
local notation "X[" l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)

set_option maxHeartbeats 1600000 in
theorem eventually_integrable_and_tendsto_bulkOrbital_full_radial_movingOffsets
    (l : ℕ→ℕ) (W : ℕ→ℝ) (hW : ∀ n,0≤W n)
    (a : ℕ→ℂ) (d : ℕ→F→ℂ)
    (Z : ∀ n,Y[l n]→V[l n]) (hZ : ∀ n,Measurable (Z n))
    (μ : ∀ n,Measure R[l n]) (ν : ∀ n,Measure Y[l n]) (κ : ∀ n,Measure C[l n])
    [∀ n,IsProbabilityMeasure (μ n)] [∀ n,SFinite (ν n)] [∀ n,SFinite (κ n)]
    (ρ e : ℝ) :
    let H := complexUnitaryHaar F
    let P n (D : Set R[l n]) := H.prod (((μ n).restrict D).prod ((ν n).prod (κ n)))
    let P₀ n := P n (ginibreScalarWishartTube ρ)
    let P₁ n := P n (crossoverWishartRadiusBadSet ρ)
    let Pfull n := H.prod ((μ n).prod ((ν n).prod (κ n)))
    let z (n : ℕ) (i : F) := a n+(((Real.sqrt ((l n+1:ℝ)*W n))⁻¹:ℝ):ℂ)*d n i
    let x n := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm
    let γ (n : ℕ) (y : Y[l n]) := crossoverCompactDecodedChartIncrements (Z n y)
    let A n : Set Y[l n] := {y | (∀ i,ginibreAngularStepEnergy (y i)<e) ∧ ginibreOrderedFinProduct y=1}
    let v (n : ℕ) (u : G) (y : Y[l n]) := (A n).indicator (fun y₀ ↦
      Complex.exp (crossoverSchurShiftedRadialExponent (a n) (d n) (W n)
        (fun i : J[l n] ↦ u*ginibreGroupIntervalProduct (γ n y₀) 0 i.val))) y
    let tail n (p : G×E[l n]) := ginibreCanonicalSchurEnergyTail (a n) (z n) (W n) 0 (x n p.2.2.2)
      p.2.1 (ginibreClosedHeightReadout p.1 (γ n p.2.2.1))
    let f n := crossoverBulkCanonicalOrbitalMark (Z n) (a n) (d n) (W n)
    (∀ n,∀ᵐ y ∂ν n,y∈A n) →
    ∀ {Ku Kp Kt Kα : ℝ≥0∞},Ku≠⊤ → Kp≠⊤ → Kt≠⊤ → Kα≠⊤ →
      (∀ᶠ n in atTop,(ν n) univ≤Ku ∧ (κ n) univ≤Kp) →
      (∀ᶠ n in atTop,∀ u : G,(∫⁻ y,‖v n u y‖ₑ^4 ∂ν n)≤Kα) →
      ∀ E : ℕ→ℝ≥0∞,Tendsto E atTop (𝓝 0) →
      (∀ᶠ n in atTop,(∫⁻ p,(tail n p)^4 ∂Pfull n)≤Kt ∧ (∫⁻ p,(tail n p)^4 ∂P₁ n)≤Kt*E n) →
      ∀ {c : ℂ},Tendsto (fun n ↦ ∫ p,f n p ∂P₀ n) atTop (𝓝 c) →
        (∀ᶠ n in atTop,Integrable (f n) (Pfull n)) ∧
          Tendsto (fun n ↦ ∫ p,f n p ∂Pfull n) atTop (𝓝 c) := by
  intro H P P₀ P₁ Pfull z x γ A v tail f hA Ku Kp Kt Kα hKu hKp hKt hKα hMass hAngular E hE hTail c hLim
  let w (n : ℕ) (p : G×E[l n]) := ‖v n p.1 p.2.2.1‖ₑ
  let : IsProbabilityMeasure H := inferInstanceAs (IsProbabilityMeasure (complexUnitaryHaar F))
  have hEq n : P₀ n+P₁ n=Pfull n := by
    unfold P₀ P₁ P Pfull
    rw [crossoverWishartRadiusBadSet_eq_compl_tube,← Measure.prod_add,← Measure.add_prod,
      Measure.restrict_add_restrict_compl (measurableSet_ginibreScalarWishartTube ρ)]
  have hv n : Measurable (fun p : G×Y[l n] ↦ ‖v n p.1 p.2‖ₑ) := by
    let g (p : G×Y[l n]) := crossoverSchurShiftedRadialExponent (a n) (d n) (W n)
      (fun i : J[l n] ↦ p.1*ginibreGroupIntervalProduct (γ n p.2) 0 i.val)
    have hm : Measurable g := measurable_crossoverSchurShiftedRadialExponent_joint_anchor
      (γ n) (measurable_crossoverCompactDecodedChartIncrements.comp (hZ n)) (a n) (d n) (W n)
    have hB : MeasurableSet (A n) := (measurableSet_crossoverRetainedAngularChart e).inter
      ((measurable_ginibreOrderedFinProduct (l n+1)) (measurableSet_singleton 1))
    have hI := (Complex.continuous_exp.measurable.comp hm).indicator (measurable_snd hB)
    have hPt (p : G×Y[l n]) : (Prod.snd ⁻¹' A n).indicator (Complex.exp ∘ g) p=v n p.1 p.2 := by
      change (Prod.snd ⁻¹' A n).indicator (Complex.exp ∘ g) p=(A n).indicator _ p.2
      by_cases hp : p.2∈A n
      · rw [indicator_of_mem hp,indicator_of_mem (show p∈Prod.snd ⁻¹' A n from hp)]
        rfl
      · rw [indicator_of_notMem hp,indicator_of_notMem (show p∉Prod.snd ⁻¹' A n from hp)]
    simpa only [hPt] using hI.enorm
  have hw n : Measurable (w n) := by
    let read (p : G×E[l n]) : G×Y[l n] := (p.1,p.2.2.1)
    have hr : Measurable read := measurable_fst.prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
    change Measurable ((fun p : G×Y[l n] ↦ ‖v n p.1 p.2‖ₑ) ∘ read)
    exact (hv n).comp hr
  have ht n : Measurable (tail n) := by
    let y (p : G×E[l n]) := p.2.2.1
    have hy : Measurable y := measurable_fst.comp (measurable_snd.comp measurable_snd)
    let read (p : G×E[l n]) : X[l n]×R[l n]×Y[l n] :=
      (x n p.2.2.2,p.2.1,ginibreClosedHeightReadout p.1 (γ n (y p)))
    have hx : Measurable (fun p : G×E[l n] ↦ x n p.2.2.2) := (x n).measurable.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hγ : Measurable (γ n) := measurable_crossoverCompactDecodedChartIncrements.comp (hZ n)
    have hY : Measurable (fun p : G×E[l n] ↦ ginibreClosedHeightReadout p.1 (γ n (y p))) :=
      (measurable_ginibreClosedHeightReadout (l n)).comp (measurable_fst.prodMk (hγ.comp hy))
    have hr : Measurable read := hx.prodMk ((measurable_fst.comp measurable_snd).prodMk hY)
    let g (p : X[l n]×R[l n]×Y[l n]) := ginibreCanonicalSchurEnergyTail (a n) (z n) (W n) 0 p.1 p.2.1 p.2.2
    have hm : Measurable g := measurable_ginibreCanonicalSchurEnergyTail (a n) (z n) (W n) 0
    change Measurable (g ∘ read)
    exact hm.comp hr
  have hDom : ∀ᶠ n in atTop,∀ᵐ p ∂(P₀ n+P₁ n),‖f n p‖ₑ≤w n p*tail n p := .of_forall fun n ↦ by
    rw [hEq]
    have hp : ∀ᵐ p : G×E[l n] ∂Pfull n,p.2.2.1∈A n :=
      (Measure.quasiMeasurePreserving_fst.comp
        (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)).ae (hA n)
    filter_upwards [hp] with p hp
    unfold f crossoverBulkCanonicalOrbitalMark w v
    dsimp only
    rw [indicator_of_mem hp,enorm_mul,enorm_mul,← ofReal_norm (compactPhaseCharacter _ _),
      norm_compactPhaseCharacter,ENNReal.ofReal_one,one_mul]
    exact mul_le_mul' le_rfl (enorm_ginibreCanonicalShiftedSchurIntegral_le_tail_zero _ _ (hW n) _ _ _)
  let M₀ := Ku*Kp
  let K₀ := (Kp*Kα)^(1/2:ℝ)*M₀^(1/2:ℝ)
  let H₀ := Kt^(1/2:ℝ)*M₀^(1/2:ℝ)
  let e₀ n := (Kt*E n)^(1/2:ℝ)*M₀^(1/2:ℝ)
  have hM₀ : M₀≠⊤ := ENNReal.mul_ne_top hKu hKp
  have hK₀ : K₀≠⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top hKp hKα))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM₀)
  have hH₀ : H₀≠⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hKt)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM₀)
  have he₀ : Tendsto e₀ atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul hE (Or.inr hKt)
    rw [mul_zero] at h
    have hp := h.ennrpow_const (1/2:ℝ)
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hp
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hp (Or.inr
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM₀))
  have hMom : ∀ᶠ n in atTop,(∫⁻ p,(w n p)^2 ∂(P₀ n+P₁ n))≤K₀ ∧
      (∫⁻ p,(tail n p)^2 ∂(P₀ n+P₁ n))≤H₀ ∧ (∫⁻ p,(tail n p)^2 ∂P₁ n)≤e₀ n := by
    filter_upwards [hMass,hAngular,hTail] with n hm ha hh
    have hp : Pfull n univ≤M₀ := by
      change (H.prod ((μ n).prod ((ν n).prod (κ n)))) univ≤_
      rw [← Set.univ_prod_univ,Measure.prod_prod,measure_univ,one_mul,
        ← Set.univ_prod_univ,Measure.prod_prod,measure_univ,one_mul,← Set.univ_prod_univ,Measure.prod_prod]
      exact mul_le_mul' hm.1 hm.2
    have h₁ : P₁ n≤Pfull n := hEq n ▸ le_add_of_nonneg_left bot_le
    have hw₄ : (∫⁻ p,(w n p)^4 ∂Pfull n)≤Kp*Kα := by
      have ht := lintegral_prod_of_angular_moment_bound H (μ n) (ν n) (κ n) ((hv n).pow_const 4) ha
      rw [measure_univ,one_mul] at ht
      exact ht.trans (mul_le_mul' hm.2 le_rfl)
    rw [hEq]
    exact ⟨lintegral_pow_two_le_of_fourth _ (hw n) hw₄ hp,
      lintegral_pow_two_le_of_fourth _ (ht n) hh.1 hp,
      lintegral_pow_two_le_of_fourth _ (ht n) hh.2 ((h₁ univ).trans hp)⟩
  have hResult := eventually_integrable_and_tendsto_orbital_of_radial_sector P₀ P₁ f
    (fun n ↦ measurable_crossoverBulkCanonicalOrbitalMark _ (hZ n) _ _ _)
    w tail hw ht hDom hK₀ hH₀ e₀ he₀ hMom hLim
  simpa only [hEq] using hResult

set_option maxHeartbeats 1600000 in
theorem eventually_integrable_and_tendsto_bulkOrbital_full_radial
    (l : ℕ→ℕ) (W : ℕ→ℝ) (hW : ∀ n,0≤W n)
    (a : ℕ→ℂ) (d : F→ℂ)
    (Z : ∀ n,Y[l n]→V[l n]) (hZ : ∀ n,Measurable (Z n))
    (μ : ∀ n,Measure R[l n]) (ν : ∀ n,Measure Y[l n]) (κ : ∀ n,Measure C[l n])
    [∀ n,IsProbabilityMeasure (μ n)] [∀ n,SFinite (ν n)] [∀ n,SFinite (κ n)]
    (ρ e : ℝ) :
    let H := complexUnitaryHaar F
    let P n (D : Set R[l n]) := H.prod (((μ n).restrict D).prod ((ν n).prod (κ n)))
    let P₀ n := P n (ginibreScalarWishartTube ρ)
    let P₁ n := P n (crossoverWishartRadiusBadSet ρ)
    let Pfull n := H.prod ((μ n).prod ((ν n).prod (κ n)))
    let z (n : ℕ) (i : F) := a n+(((Real.sqrt ((l n+1:ℝ)*W n))⁻¹:ℝ):ℂ)*d i
    let x n := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm
    let γ (n : ℕ) (y : Y[l n]) := crossoverCompactDecodedChartIncrements (Z n y)
    let A n : Set Y[l n] := {y | (∀ i,ginibreAngularStepEnergy (y i)<e) ∧ ginibreOrderedFinProduct y=1}
    let v (n : ℕ) (u : G) (y : Y[l n]) := (A n).indicator (fun y₀ ↦
      Complex.exp (crossoverSchurShiftedRadialExponent (a n) d (W n)
        (fun i : J[l n] ↦ u*ginibreGroupIntervalProduct (γ n y₀) 0 i.val))) y
    let tail n (p : G×E[l n]) := ginibreCanonicalSchurEnergyTail (a n) (z n) (W n) 0 (x n p.2.2.2)
      p.2.1 (ginibreClosedHeightReadout p.1 (γ n p.2.2.1))
    let f n := crossoverBulkCanonicalOrbitalMark (Z n) (a n) d (W n)
    (∀ n,∀ᵐ y ∂ν n,y∈A n) →
    ∀ {Ku Kp Kt Kα : ℝ≥0∞},Ku≠⊤ → Kp≠⊤ → Kt≠⊤ → Kα≠⊤ →
      (∀ᶠ n in atTop,(ν n) univ≤Ku ∧ (κ n) univ≤Kp) →
      (∀ᶠ n in atTop,∀ u : G,(∫⁻ y,‖v n u y‖ₑ^4 ∂ν n)≤Kα) →
      ∀ E : ℕ→ℝ≥0∞,Tendsto E atTop (𝓝 0) →
      (∀ᶠ n in atTop,(∫⁻ p,(tail n p)^4 ∂Pfull n)≤Kt ∧ (∫⁻ p,(tail n p)^4 ∂P₁ n)≤Kt*E n) →
      ∀ {c : ℂ},Tendsto (fun n ↦ ∫ p,f n p ∂P₀ n) atTop (𝓝 c) →
        (∀ᶠ n in atTop,Integrable (f n) (Pfull n)) ∧
          Tendsto (fun n ↦ ∫ p,f n p ∂Pfull n) atTop (𝓝 c) :=
  eventually_integrable_and_tendsto_bulkOrbital_full_radial_movingOffsets l W hW a (fun _ ↦ d) Z hZ μ ν κ ρ e


end NHBandPoisson
