module

public import NHBandPoisson.CrossoverBulkMovingBorderProbability
public import NHBandPoisson.CrossoverBulkRadialRatioAllAnchors
public import NHBandPoisson.CrossoverBulkRawSchurMark

/-! On a retained section the radial, angular, positive, and ordinary
determinant changes can be passed through the same clipped Haar test. -/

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
theorem eventually_integrable_and_tendsto_integral_crossoverBulkMovingClippedSection_with_positive_clip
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
    (f : ℂ→ᵇℂ) (hf : UniformContinuous f) {m p : ℝ} (hm : 0<m) (hp : 0<p) :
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
    let mark n (v : E[l n]) (d : F→ℂ) (T : M) :=
      R n v d*(crossoverComplexClip m hm (U n v d)*
        (crossoverComplexClip p hp (Real.exp (P n v T):ℂ)*f (D n v d T)))
    (∀ n,MeasurableSet (Cut n)) →
    (∀ e>0,∀ᶠ n in atTop,∀ i,‖z n (d n) i‖≤1 ∧ ‖z n (d n) i-a n‖≤e) →
    (∀ e>0,∀ᶠ n in atTop,∀ i,‖z n d₀ i‖≤1 ∧ ‖z n d₀ i-a n‖≤e) →
    (∀ e>0,Tendsto (fun n ↦ ρ n {v | v∈Cut n ∧ e<‖U n v (d n)-U n v d₀‖}) atTop (𝓝 0)) →
    (∀ e>0,Tendsto (fun n ↦ ρ n {v | v∈Cut n ∧ e<‖crossoverComplexClip p hp (Real.exp (P n v (T n)):ℂ)-
      crossoverComplexClip p hp (Real.exp (P n v T₀):ℂ)‖}) atTop (𝓝 0)) →
    ∀ {M₀ K : ℝ≥0∞},M₀≠⊤ → K≠⊤ →
      (∀ᶠ n in atTop,ρ n univ≤M₀) → (∀ᶠ n in atTop,(∫⁻ v,‖A n v‖ₑ^2 ∂ρ n)≤K) →
      (∀ᶠ n in atTop,IntegrableOn (fun v ↦ A n v*mark n v (d n) (T n)) (Cut n) (ρ n) ∧
        IntegrableOn (fun v ↦ A n v*mark n v d₀ T₀) (Cut n) (ρ n)) ∧
      Tendsto (fun n ↦ (∫ v in Cut n,A n v*mark n v (d n) (T n) ∂ρ n)-
        (∫ v in Cut n,A n v*mark n v d₀ T₀ ∂ρ n)) atTop (𝓝 0) := by
  intro ρ Cut γ x y z R U P D mark hCut hz hz₀ hU hPos M₀ K hM₀ hK hMass hSq
  have hd' : Tendsto (fun n ↦ diagonal (d n)) atTop (𝓝 (diagonal d₀)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine (tendsto_iff_norm_sub_tendsto_zero.mp hd).congr fun n ↦ ?_
    change ‖d n-d₀‖=‖diagonal (d n)-diagonal d₀‖
    rw [diagonal_sub,l2_opNorm_diagonal]
    rfl
  have hBorder := tendsto_measure_crossoverBulkPhysicalBorderDeterminant_movingOffsets
    l hl hSize a hδ ha (fun n ↦ z n (d n)) (fun n ↦ z n d₀) hz hz₀ W hW hWide hτ hTime
    (fun n ↦ diagonal (d n)) T (diagonal d₀) T₀ hd' hT hD₀ hT₀ (fun _ _ ↦ u) Z b hb₀ hb
    μ ν κ hC hMassR hTight
  have hF := tendsto_measure_crossoverMovingMark_map_sub ρ Cut
    (fun n v ↦ D n v (d n) (T n)) (fun n v ↦ D n v d₀ T₀) f hf hBorder
  have hRad : ∀ e>0,Tendsto (fun n ↦ ρ n {v | v∈Cut n ∧ e<‖R n v (d n)-R n v d₀‖}) atTop (𝓝 0) := by
    intro e he
    let r := min 1 (e/2)
    have hr : 0<r := lt_min zero_lt_one (half_pos he)
    have hV (n : ℕ) : ‖diagonal (d n)‖≤V₀ := by rw [l2_opNorm_diagonal]; exact hDn n
    have h₁ := eventually_crossoverBulkRetainedRadialCorrection_near_one_all_anchors_movingOffsets
      l hl hSize a hδ ha d hD hV₀ hV W hW hTime Z b hb₀ hb hr
    have h₂ := eventually_crossoverBulkRetainedRadialCorrection_near_one_all_anchors
      l hl hSize a hδ ha d₀ hD₀ W hW hTime Z b hb₀ hb hr
    apply tendsto_const_nhds.congr'
    filter_upwards [h₁,h₂] with n h₁ h₂
    have hBound (v : E[l n]) (hv : v∈Cut n) : ‖R n v (d n)-R n v d₀‖≤e := by
      let Rdet := crossoverBulkPhysicalShiftedRadialDeterminant (fun _ : Y[l n] ↦ u) (Z n) (a n)
      have hAux (s : ℂ) (hs : ‖s-1‖<r) : crossoverComplexClip 2 (by norm_num) s=s := by
        apply crossoverComplexClip_eq_self_of_norm_le _
        have hi := (norm_add_le (s-1) (1:ℂ))
        rw [sub_add_cancel,norm_one] at hi
        linarith only [hi,hs,min_le_left (1:ℝ) (e/2)]
      have hU := (h₁ u v hv).2.2
      have hV := (h₂ u v hv).2.2
      change ‖Rdet (z n (d n)) v/Rdet (fun _ ↦ a n) v-1‖<r at hU
      change ‖Rdet (z n d₀) v/Rdet (fun _ ↦ a n) v-1‖<r at hV
      unfold R
      rw [hAux _ hU,hAux _ hV]
      calc
        _ ≤ ‖Rdet (z n (d n)) v/Rdet (fun _ ↦ a n) v-1‖+
              ‖1-Rdet (z n d₀) v/Rdet (fun _ ↦ a n) v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ e/2+e/2 := add_le_add (hU.le.trans (min_le_right _ _))
            ((norm_sub_rev _ _).trans_le (hV.le.trans (min_le_right _ _)))
        _ = e := add_halves _
    have hEmpty : {v | v∈Cut n ∧ e<‖R n v (d n)-R n v d₀‖}=∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ hv.2.not_ge (hBound v hv.1)
    rw [hEmpty,measure_empty]
  have hAng := tendsto_measure_crossoverMovingMark_map_sub ρ Cut
    (fun n v ↦ U n v (d n)) (fun n v ↦ U n v d₀) (crossoverComplexClip m hm)
    (uniformContinuous_crossoverComplexClip _) hU
  let P₁ n v := crossoverComplexClip p hp (Real.exp (P n v (T n)):ℂ)
  let P₀ n v := crossoverComplexClip p hp (Real.exp (P n v T₀):ℂ)
  let U₁ n v := crossoverComplexClip m hm (U n v (d n))
  let U₀ n v := crossoverComplexClip m hm (U n v d₀)
  let B₁ n v := f (D n v (d n) (T n))
  let B₀ n v := f (D n v d₀ T₀)
  have hPF := tendsto_measure_crossoverMovingMark_mul_sub ρ Cut P₁ B₁ P₀ B₀
    hp.le (norm_nonneg f) (.of_forall fun n v _ ↦
      ⟨norm_crossoverComplexClip_le_radius _ _,f.norm_coe_le_norm _⟩) hPos hF
  have hUPF := tendsto_measure_crossoverMovingMark_mul_sub ρ Cut U₁ (fun n v ↦ P₁ n v*B₁ n v)
    U₀ (fun n v ↦ P₀ n v*B₀ n v) hm.le (show 0≤p*‖f‖ by positivity) (.of_forall fun n v _ ↦ by
      refine ⟨norm_crossoverComplexClip_le_radius _ _,?_⟩
      rw [norm_mul]
      exact (mul_le_mul (norm_crossoverComplexClip_le_radius _ _) (f.norm_coe_le_norm _)
        (norm_nonneg _) hp.le)) hAng hPF
  have hMark := tendsto_measure_crossoverMovingMark_mul_sub ρ Cut (fun n v ↦ R n v (d n))
    (fun n v ↦ U₁ n v*(P₁ n v*B₁ n v)) (fun n v ↦ R n v d₀)
    (fun n v ↦ U₀ n v*(P₀ n v*B₀ n v)) (show 0≤(2:ℝ) by norm_num)
    (show 0≤m*(p*‖f‖) by positivity) (.of_forall fun n v _ ↦ by
      refine ⟨norm_crossoverComplexClip_le_radius _ _,?_⟩
      rw [norm_mul,norm_mul]
      have hP : ‖P₀ n v‖*‖B₀ n v‖≤p*‖f‖ := by
        refine (mul_le_mul (norm_crossoverComplexClip_le_radius hp _) (f.norm_coe_le_norm _)
          (norm_nonneg _) hp.le)
      exact mul_le_mul (norm_crossoverComplexClip_le_radius hm _) hP (by positivity) hm.le)
    hRad hUPF
  have hMeas (n : ℕ) (d : F→ℂ) (T : M) (hT : T.trace=0) : Measurable (fun v ↦ mark n v d T) := by
    have hZγ : Measurable (fun v : E[l n] ↦ γ n v) :=
      (measurable_crossoverCompactDecodedChartIncrements.comp (hZ n)).comp
        (measurable_fst.comp measurable_snd)
    have hU : Measurable (fun v : E[l n] ↦ U n v d) :=
      Complex.continuous_exp.measurable.comp ((measurable_crossoverSchurShiftedRadialExponent
        (a n) d (W n)).comp (measurable_pi_iff.mpr fun i ↦ measurable_const.mul
          ((measurable_ginibreGroupIntervalProduct _ 0 i.val).comp hZγ)))
    have hP : Measurable (fun v : E[l n] ↦ P n v T) :=
      (measurable_crossoverSourcePositiveShiftedExponent _ _ _ hT).comp
        ((ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm.measurable.comp
          (measurable_snd.comp measurable_snd))
    have hR : Measurable (fun v : E[l n] ↦ R n v d) :=
      (crossoverComplexClip 2 (by norm_num)).continuous.measurable.comp
        ((measurable_crossoverBulkPhysicalShiftedRadialDeterminant measurable_const (hZ n)
          (a n) (z n d)).div (measurable_crossoverBulkPhysicalShiftedRadialDeterminant
            measurable_const (hZ n) (a n) (fun _ ↦ a n)))
    have hB : Measurable (fun v : E[l n] ↦ D n v d T) :=
      measurable_crossoverBulkPhysicalBorderDeterminant_joint
        ((ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm.measurable.comp
          (measurable_snd.comp measurable_snd))
        ((measurable_ginibreClosedHeightReadout (l n)).comp (measurable_const.prodMk hZγ))
        measurable_fst (W n) (a n) (by linarith only [ha n,hδ]) (z n d)
        measurable_const measurable_const
    exact hR.mul (((crossoverComplexClip m hm).continuous.measurable.comp hU).mul
      (((crossoverComplexClip p hp).continuous.measurable.comp
        (Complex.continuous_ofReal.measurable.comp hP.exp)).mul (f.continuous.measurable.comp hB)))
  have hB n v d T : ‖mark n v d T‖≤2*m*p*‖f‖ := by
    unfold mark
    simp only [norm_mul]
    have hP : ‖crossoverComplexClip p hp (Real.exp (P n v T):ℂ)‖*‖f (D n v d T)‖≤p*‖f‖ :=
      (mul_le_mul (norm_crossoverComplexClip_le_radius hp _) (f.norm_coe_le_norm _)
        (norm_nonneg _) hp.le)
    have hU := mul_le_mul (norm_crossoverComplexClip_le_radius hm (U n v d)) hP (by positivity) hm.le
    exact (mul_le_mul (show ‖R n v d‖≤2 from norm_crossoverComplexClip_le_radius (by norm_num) _) hU
      (by positivity) (by norm_num)).trans_eq (by ring)
  exact eventually_integrable_and_tendsto_integral_crossoverWeightedMovingMark_sub ρ Cut hCut A
    (fun n v ↦ mark n v (d n) (T n)) (fun n v ↦ mark n v d₀ T₀) hA
    (fun n ↦ hMeas n _ _ (hTt n)) (fun n ↦ hMeas n _ _ hT₀) hM₀ hK hMass hSq
    (by positivity : 0≤2*m*p*‖f‖) (.of_forall fun n v _ ↦ ⟨hB n v _ _,hB n v _ _⟩) hMark

set_option maxHeartbeats 8200000 in
theorem eventually_integrable_and_tendsto_integral_crossoverBulkMovingClippedSection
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
    (f : ℂ→ᵇℂ) (hf : UniformContinuous f) {m : ℝ} (hm : 0<m) :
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
    let mark n (v : E[l n]) (d : F→ℂ) (T : M) :=
      R n v d*(crossoverComplexClip m hm (U n v d)*
        (crossoverComplexClip 1 zero_lt_one (Real.exp (P n v T):ℂ)*f (D n v d T)))
    (∀ n,MeasurableSet (Cut n)) →
    (∀ e>0,∀ᶠ n in atTop,∀ i,‖z n (d n) i‖≤1 ∧ ‖z n (d n) i-a n‖≤e) →
    (∀ e>0,∀ᶠ n in atTop,∀ i,‖z n d₀ i‖≤1 ∧ ‖z n d₀ i-a n‖≤e) →
    (∀ e>0,Tendsto (fun n ↦ ρ n {v | v∈Cut n ∧ e<‖U n v (d n)-U n v d₀‖}) atTop (𝓝 0)) →
    (∀ e>0,Tendsto (fun n ↦ ρ n {v | v∈Cut n ∧ e < |P n v (T n)-P n v T₀|}) atTop (𝓝 0)) →
    ∀ {M₀ K : ℝ≥0∞},M₀≠⊤ → K≠⊤ →
      (∀ᶠ n in atTop,ρ n univ≤M₀) → (∀ᶠ n in atTop,(∫⁻ v,‖A n v‖ₑ^2 ∂ρ n)≤K) →
      (∀ᶠ n in atTop,IntegrableOn (fun v ↦ A n v*mark n v (d n) (T n)) (Cut n) (ρ n) ∧
        IntegrableOn (fun v ↦ A n v*mark n v d₀ T₀) (Cut n) (ρ n)) ∧
      Tendsto (fun n ↦ (∫ v in Cut n,A n v*mark n v (d n) (T n) ∂ρ n)-
        (∫ v in Cut n,A n v*mark n v d₀ T₀ ∂ρ n)) atTop (𝓝 0) := by
  intro ρ Cut γ x y z R U P D mark hCut hz hz₀ hU hPos M₀ K hM₀ hK hMass hSq
  refine eventually_integrable_and_tendsto_integral_crossoverBulkMovingClippedSection_with_positive_clip
    l hl hSize a hδ hτ ha W hW hWide hTime d d₀ hd hD hD₀ hV₀ hDn T T₀ hT hTt hT₀ u Z hZ b hb₀ hb
    μ ν κ hC hMassR hTight A hA f hf hm zero_lt_one hCut hz hz₀ hU ?_ hM₀ hK hMass hSq
  intro e he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hPos e he)
    (.of_forall fun _ ↦ zero_le) (.of_forall fun n ↦ measure_mono fun v hv ↦
      ⟨hv.1,hv.2.trans_le (norm_crossoverComplexClip_exp_real_sub_le _ _)⟩)


end NHBandPoisson
