module

public import NHBandPoisson.CrossoverBulkMovingClippedSection
public import NHBandPoisson.CrossoverMovingMarkUnclipping

/-! Product moments remove the source clips after the moving
Schur marks have been compared on the retained section. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator BoundedContinuousFunction

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "G" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "V[" l "]" => J[l]×(F×F)→ℝ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "Y[" l "]" => J[l]→G
local notation "E[" l "]" => (J[l]→M)×(Y[l]×(Fin l→X))

set_option maxHeartbeats 8200000 in
theorem eventually_integrable_and_tendsto_integral_crossoverBulkMovingRawSection
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hSize : ∀ n,3≤l n+1)
    (a : ℕ→ℂ) {δ τ : ℝ} (hδ : 0<δ) (hτ : 0<τ) (ha : ∀ n,δ≤1-‖a n‖^2)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWide : Tendsto W atTop atTop)
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (d : ℕ→F→ℂ) (d₀ : F→ℂ) (hd : Tendsto d atTop (𝓝 d₀))
    (hD : ∀ n,(diagonal (d n)).trace=0) (hD₀ : (diagonal d₀).trace=0)
    {V₀ : ℝ} (hV₀ : 0≤V₀) (hDn : ∀ n,‖d n‖≤V₀)
    (T : ℕ→M) (T₀ : M) (hT : Tendsto T atTop (𝓝 T₀))
    (hTt : ∀ n,(T n).trace=0) (hT₀ : T₀.trace=0)
    (u : G) (Z : ∀ n,Y[l n]→V[l n]) (hZ : ∀ n,Measurable (Z n))
    (b : ℕ→ℝ) (hb₀ : ∀ n,0≤b n) (hb : Tendsto b atTop (𝓝 0))
    (μ : ∀ n,Measure (J[l n]→M)) (ν : ∀ n,Measure (Y[l n]))
    (κ : ∀ n,Measure (Fin (l n)→X)) [∀ n,SFinite (ν n)] [∀ n,SFinite (κ n)]
    {C : ℝ} (hC : 0≤C)
    (hMassR : ∀ᶠ n in atTop,(μ n) univ*(ν n) univ≤ENNReal.ofReal C)
    (hTight : ∀ e>0,∃ K>0,∀ᶠ n in atTop,κ n
      (((ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm) ⁻¹' crossoverPhysicalFrameHeightExit K)≤ENNReal.ofReal e)
    (A : ∀ n,E[l n]→ℂ) (hA : ∀ n,Measurable (A n))
    (f : ℂ→ᵇℂ) (hf : UniformContinuous f) :
    let ρ n := (μ n).prod ((ν n).prod (κ n))
    let Cut n := crossoverBulkRetainedNormalizedChart (fun _ : Y[l n] ↦ u) (Z n) (b n)
    let γ (n : ℕ) (v : E[l n]) := crossoverCompactDecodedChartIncrements (Z n v.2.1)
    let x (n : ℕ) (v : E[l n]) := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm v.2.2
    let y (n : ℕ) (v : E[l n]) := ginibreClosedHeightReadout u (γ n v)
    let z n (d : F→ℂ) (i : F) := a n+(((Real.sqrt ((l n+1:ℝ)*W n))⁻¹:ℝ):ℂ)*d i
    let R n (v : E[l n]) (d : F→ℂ) :=
      let H := crossoverBulkPhysicalShiftedRadialDeterminant (fun _ : Y[l n] ↦ u) (Z n) (a n)
      crossoverComplexClip 2 (by norm_num) (H (z n d) v/H (fun _ ↦ a n) v)
    let U n (v : E[l n]) (d : F→ℂ) :=
      Complex.exp (crossoverSchurShiftedRadialExponent (a n) d (W n)
        (fun i : J[l n] ↦ u*ginibreGroupIntervalProduct (γ n v) 0 i.val))
    let P n (v : E[l n]) (T : M) := crossoverSourcePositiveShiftedExponent (W n) (a n) T (x n v)
    let D n (v : E[l n]) (d : F→ℂ) (T : M) :=
      crossoverBulkPhysicalBorderDeterminant (a n) (z n d) (x n v) (y n v) v.1 (W n) (diagonal d) T
    let Pexp n v T := (Real.exp (P n v T):ℂ)
    let B n v d T := R n v d*f (D n v d T)
    let raw n (v : E[l n]) (d : F→ℂ) (T : M) := B n v d T*(U n v d*Pexp n v T)
    let Bnd n v d T := max 1 ‖U n v d‖*max 1 ‖Pexp n v T‖
    (∀ n,MeasurableSet (Cut n)) →
    (∀ e>0,∀ᶠ n in atTop,∀ i,‖z n (d n) i‖≤1 ∧ ‖z n (d n) i-a n‖≤e) →
    (∀ e>0,∀ᶠ n in atTop,∀ i,‖z n d₀ i‖≤1 ∧ ‖z n d₀ i-a n‖≤e) →
    (∀ e>0,Tendsto (fun n ↦ ρ n {v | v∈Cut n ∧ e<‖U n v (d n)-U n v d₀‖}) atTop (𝓝 0)) →
    (∀ e>0,Tendsto (fun n ↦ ρ n {v | v∈Cut n ∧ e<‖Pexp n v (T n)-Pexp n v T₀‖}) atTop (𝓝 0)) →
    ∀ {M₀ K M₁ : ℝ≥0∞},M₀≠⊤ → K≠⊤ → M₁≠⊤ →
      (∀ᶠ n in atTop,ρ n univ≤M₀) → (∀ᶠ n in atTop,(∫⁻ v,‖A n v‖ₑ^2 ∂ρ n)≤K) →
      (∀ᶠ n in atTop,(∫⁻ v in Cut n,ENNReal.ofReal (Bnd n v (d n) (T n))^4 ∂ρ n)≤M₁ ∧
        (∫⁻ v in Cut n,ENNReal.ofReal (Bnd n v d₀ T₀)^4 ∂ρ n)≤M₁) →
      let diff n (v : E[l n]) := A n v*(raw n v (d n) (T n)-raw n v d₀ T₀)
      (∀ᶠ n in atTop,IntegrableOn (diff n) (Cut n) (ρ n)) ∧
      Tendsto (fun n ↦ ∫ v in Cut n,diff n v ∂ρ n) atTop (𝓝 0) := by
  intro ρ Cut γ x y z R U P D Pexp B raw Bnd hCut hz hz₀ hU hPos M₀ K M₁ hM₀ hK hM₁ hMass hSq hPow diff
  let ν' n := (ρ n).restrict (Cut n)
  have hZγ (n : ℕ) : Measurable (fun v : E[l n] ↦ γ n v) :=
    (measurable_crossoverCompactDecodedChartIncrements.comp (hZ n)).comp
      (measurable_fst.comp measurable_snd)
  have hMU (n : ℕ) (d : F→ℂ) : Measurable (fun v : E[l n] ↦ U n v d) :=
    Complex.continuous_exp.measurable.comp ((measurable_crossoverSchurShiftedRadialExponent
      (a n) d (W n)).comp (measurable_pi_iff.mpr fun i ↦ measurable_const.mul
        ((measurable_ginibreGroupIntervalProduct _ 0 i.val).comp (hZγ n))))
  have hMP (n : ℕ) (T : M) (hT : T.trace=0) : Measurable (fun v : E[l n] ↦ Pexp n v T) :=
    Complex.continuous_ofReal.measurable.comp ((measurable_crossoverSourcePositiveShiftedExponent _ _ _ hT).comp
      ((ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm.measurable.comp
        (measurable_snd.comp measurable_snd))).exp
  have hMB (n : ℕ) (d : F→ℂ) (T : M) : Measurable (fun v : E[l n] ↦ B n v d T) := by
    have hR : Measurable (fun v : E[l n] ↦ R n v d) :=
      (crossoverComplexClip 2 (by norm_num)).continuous.measurable.comp
        ((measurable_crossoverBulkPhysicalShiftedRadialDeterminant measurable_const (hZ n)
          (a n) (z n d)).div (measurable_crossoverBulkPhysicalShiftedRadialDeterminant
            measurable_const (hZ n) (a n) (fun _ ↦ a n)))
    have hD : Measurable (fun v : E[l n] ↦ D n v d T) :=
      measurable_crossoverBulkPhysicalBorderDeterminant_joint
        ((ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm.measurable.comp
          (measurable_snd.comp measurable_snd))
        ((measurable_ginibreClosedHeightReadout (l n)).comp (measurable_const.prodMk (hZγ n)))
        measurable_fst (W n) (a n) (by linarith only [ha n,hδ]) (z n d)
        measurable_const measurable_const
    exact hR.mul (f.continuous.measurable.comp hD)
  have hBnd (n : ℕ) (v : E[l n]) (d : F→ℂ) (T : M) : ‖B n v d T‖≤2*‖f‖ := by
    unfold B
    rw [norm_mul]
    exact mul_le_mul (norm_crossoverComplexClip_le_radius (by norm_num) _)
      (f.norm_coe_le_norm _) (norm_nonneg _) (by norm_num)
  apply eventually_integrable_and_tendsto_integral_crossoverUnclippedMark_sub ν' A
    (fun n v ↦ B n v (d n) (T n)) (fun n v ↦ B n v d₀ T₀)
    (fun n v ↦ U n v (d n)) (fun n v ↦ U n v d₀) (fun n v ↦ Pexp n v (T n)) (fun n v ↦ Pexp n v T₀)
    hA (fun n ↦ hMB n _ _) (fun n ↦ hMB n _ _) (fun n ↦ hMU n _) (fun n ↦ hMU n _)
    (fun n ↦ hMP n _ (hTt n)) (fun n ↦ hMP n _ hT₀) (by positivity : 0≤2*‖f‖)
    (.of_forall fun n ↦ .of_forall fun v ↦ ⟨hBnd n v _ _,hBnd n v _ _⟩) hK hM₁
    (hSq.mono fun n hn ↦ (lintegral_mono' Measure.restrict_le_self le_rfl).trans hn) hPow
  intro r hr hr'
  have hP := tendsto_measure_crossoverMovingMark_map_sub ρ Cut
    (fun n v ↦ Pexp n v (T n)) (fun n v ↦ Pexp n v T₀)
    (crossoverComplexClip r hr) (uniformContinuous_crossoverComplexClip _) hPos
  obtain ⟨hI,hL⟩ := eventually_integrable_and_tendsto_integral_crossoverBulkMovingClippedSection_with_positive_clip
    l hl hSize a hδ hτ ha W hW hWide hTime d d₀ hd hD hD₀ hV₀ hDn T T₀ hT hTt hT₀ u Z hZ b hb₀ hb
    μ ν κ hC hMassR hTight A hA f hf hr hr hCut hz hz₀ hU hP hM₀ hK hMass hSq
  let g n (v : E[l n]) (d : F→ℂ) (T : M) :=
    R n v d*(crossoverComplexClip r hr (U n v d)*
      (crossoverComplexClip r hr (Pexp n v T)*f (D n v d T)))
  let G₀ n (v : E[l n]) := A n v*(B n v (d n) (T n)*(crossoverComplexClip r hr (U n v (d n))*
    crossoverComplexClip r hr (Pexp n v (T n)))-
      B n v d₀ T₀*(crossoverComplexClip r hr (U n v d₀)*crossoverComplexClip r hr (Pexp n v T₀)))
  have hG n v : G₀ n v=A n v*g n v (d n) (T n)-A n v*g n v d₀ T₀ := by unfold G₀ g B; ring
  have hI' : ∀ᶠ n in atTop,Integrable (G₀ n) (ν' n) :=
    hI.mono fun n hn ↦ (hn.1.sub hn.2).congr (.of_forall fun v ↦ (hG n v).symm)
  refine ⟨hI',hL.congr' ?_⟩
  filter_upwards [hI] with n hn
  rw [← integral_sub hn.1 hn.2]
  exact integral_congr_ae (.of_forall fun v ↦ (hG n v).symm)

end NHBandPoisson
