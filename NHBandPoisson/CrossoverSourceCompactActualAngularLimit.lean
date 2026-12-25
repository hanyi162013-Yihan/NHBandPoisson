module

public import NHBandPoisson.CrossoverSourceCompactJointChart
public import NHBandPoisson.CrossoverSourceCompactRadialMoments
public import NHBandPoisson.CrossoverSourceMicroscopicScales
public import NHBandPoisson.CrossoverSourceCompactDecodedLinear
public import NHBandPoisson.CrossoverSourceCompactOrbitalBound
public import NHBandPoisson.CrossoverSourceWeightedExponential
public import NHBandPoisson.CrossoverSourceCompactWeightedPathTightness
public import NHBandPoisson.GinibreGramRadialIntegrability

/-! On one actual closed regular chart, the full translated angular
source exponential is replaced in weighted mean by the orbital
functional of the decoded compact path. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "H[" k "]" => complexUnitaryHaar (Fin k)
local notation "V[" k "," l "]" => (Fin (l + 1) × (Fin k × Fin k) → ℝ)

set_option maxHeartbeats 16000000 in
theorem exists_tendsto_integral_crossoverSourceCompact_actualAngularSource_on_radius_with_tightness_anchored
    (k : ℕ) (hk : 0 < k) (d : Fin k → ℂ) (hd : (Matrix.diagonal d).trace = 0)
    {T S qMax A τ : ℝ} (hT : 0 < T) (hqMax₀ : 0 ≤ qMax) (hqMax : qMax < 1)
    (hA : 0 ≤ A) (hτ : 0 < τ) {RMax : ℝ} (hRMax : 0 < RMax)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (t W q : ℕ → ℝ) (ht : ∀ j, 0 < t j) (ht₀ : Tendsto t atTop (𝓝 0))
    (hW : ∀ j, 0 < W j) (hWide : Tendsto W atTop atTop)
    (hTime : Tendsto (fun j ↦ (l j + 2 : ℝ) * t j) atTop (𝓝 T))
    (hRatio : Tendsto (fun j ↦ (l j + 2 : ℝ) / W j) atTop (𝓝 τ))
    (hWidth : Tendsto (fun j ↦ W j * t j) atTop (𝓝 S))
    (hHeatScale : ∀ j, W j * (1 - q j) / 3 = (2 * t j)⁻¹)
    (hq : ∀ j, q j ∈ Icc (0 : ℝ) qMax)
    (c : ℕ → ℂ) (hc : ∀ᶠ j in atTop, ‖c j‖ ≤ A) :
    let L j := 1 + l j
    let Ω j := Fin (L j + 1) → G[k]
    let ν j := ginibreSpectralHeatBridge k (t j) (L j)
    let p (j : ℕ) := (finRotate (L j + 1)).symm
    let a j := ginibreAngularIncrementWeight (q j)
    let e j := (Real.sqrt (W j * (L j + 1 : ℝ)))⁻¹
    ∃ (δ : ℝ) (ζ : G[k] → M[k]) (X : ∀ j, Ω j → V[k,L j]),
      0 < δ ∧
      (∀ v, ginibreAngularStepEnergy v < δ → ζ v = ginibreHermitianLogNear v.val) ∧
      Measurable ζ ∧ (∀ j, Measurable (X j)) ∧
      (∀ j x i, ‖ginibreCyclicCoordinateMatrix (X j x) i‖ ≤ RMax) ∧
      (∀ j x, ginibreCyclicCoordinateTransfer (p j) (a j) (1 - a j) (X j x) =
        ginibreCyclicCoordinateEncode (ζ ∘ x)) ∧
      ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ → ∀ (u₀ : G[k]),
      let γ j (x : Ω j) := crossoverCompactDecodedChartIncrements (X j x)
      let U j (x : Ω j) (i : Fin (L j + 1)) := u₀ * ginibreGroupIntervalProduct (γ j x) 0 i.val
      let E j : Set (Ω j) := {x | (∀ i, ginibreAngularStepEnergy (x i) < δ') ∧ ginibreOrderedFinProduct x = 1}
      let w j := (E j).indicator (fun x : Ω j ↦ Real.exp
        (crossoverCompactChartLogAmplitude (t j) (W j) (q j) (X j x) (ζ ∘ x) x))
      let F j (x : Ω j) := ((W j - k : ℝ) : ℂ) * ∑ i,
        ((ginibreRingRadialShift (fun v ↦ c j + (e j : ℂ) * d v) (U j x) i).trace -
          (ginibreRingRadialShift (fun _ ↦ c j) (U j x) i).trace)
      let O j (x : Ω j) := crossoverSourceCompactAnchoredOrbitalExponent u₀ (Matrix.diagonal d)
        (crossoverCompactBridgeInterpolatedPath (L j) (γ j x))
      (∀ᶠ j in atTop, Integrable (w j) (ν j) ∧
        Integrable (fun x ↦ w j x * ‖(E j).indicator (fun x ↦ Complex.exp (F j x)) x‖) (ν j)) ∧
      (∃ M≥0,
        (∀ᶠ j in atTop,(∫ x,w j x*‖(E j).indicator (fun x ↦ Complex.exp (F j x)) x‖ ∂ν j)≤M) ∧
        ∀ ε>0,∃ K : Set C(unitInterval,EuclideanSpace ℂ (Fin k×Fin k)),IsCompact K ∧
          ∀ᶠ j in atTop,
            (∫ x in (fun x ↦ crossoverCompactBridgeInterpolatedPath (L j) (γ j x)) ⁻¹' Kᶜ,
              w j x*‖(E j).indicator (fun x ↦ Complex.exp (F j x)) x‖ ∂ν j)≤ε) ∧
      Tendsto (fun j ↦ ∫ x, w j x * ‖(E j).indicator
        (fun x ↦ Complex.exp (F j x) - Complex.exp (O j x)) x‖ ∂ν j) atTop (𝓝 0) := by
  intro L Ω ν p a e
  let : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht j) _
  let ℓ j := (L j + 1 : ℝ)
  let z j : ℂ := ((W j - k : ℝ) : ℂ)
  let s j := z j * (e j : ℂ)^2 * (L j + 1 : ℂ)
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun j ↦ by unfold L; omega) hl
  have hℓ j : ℓ j = (l j + 2 : ℝ) := by unfold ℓ L; push_cast; ring
  have hTime' : Tendsto (fun j ↦ (L j + 1 : ℝ) * t j) atTop (𝓝 T) := by
    simpa only [← hℓ] using hTime
  obtain ⟨hMu, hQuad⟩ := tendsto_crossoverSource_microscopic_scales k ℓ W
    (fun j ↦ by unfold ℓ; positivity) hW hWide hτ (by simpa only [hℓ] using hRatio)
  let B := (Real.sqrt τ)⁻¹ + 1
  have hB : 0 < B := by unfold B; positivity
  have hMu' : ∀ᶠ j in atTop, (W j - k) * e j ≤ B :=
    hMu.eventually_le_const (lt_add_of_pos_right _ zero_lt_one)
  have hQuad' : Tendsto s atTop (𝓝 1) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hQuad
    convert h using 1
    funext j
    change s j = (((W j - k) * (e j)^2 * ℓ j : ℝ) : ℂ)
    push_cast [s, z, ℓ]
    rfl
  have hWε : ∀ᶠ j in atTop, W j * e j ≤ 2*B := by
    filter_upwards [hWide.eventually_ge_atTop (2 * (k : ℝ)),hMu'] with j hj hMuJ
    have hLe : W j ≤ 2*(W j - k) := by linarith
    have hE : 0 ≤ e j := inv_nonneg.mpr (Real.sqrt_nonneg _)
    exact (mul_le_mul_of_nonneg_right hLe hE).trans (by linarith)
  obtain ⟨R₁,hR₁,hMom⟩ := exists_eventually_lintegral_exp_crossoverSourceCompactRadial_le_anchored
    k hk d hd hT hqMax₀ hqMax hA (by positivity : 0 ≤ 2*B) (by norm_num : 0 < (4 : ℝ))
    L hL t W q ht ht₀ hW hWide hTime' hWidth hq c hc hWε
  obtain ⟨R₂,hR₂,hOrbital⟩ := exists_crossoverSourceCompact_heatChart_orbitalError_anchored k hk hqMax₀ hqMax
  obtain ⟨R₃,hR₃,hClosure⟩ := exists_crossoverSourceCompactChart_closure k hqMax₀ hqMax
  let R := min R₁ (min R₂ (min R₃ RMax))
  have hR : 0 < R := lt_min hR₁ (lt_min hR₂ (lt_min hR₃ hRMax))
  have hRM : R ≤ RMax := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨P,δ₀,m,C,ζ,X,hP,hδ₀,_,hm₀,hm,hC,hζM,hHerm,hζ,hConj,hLog,hLogMom,
    hX,hRad,hTr,hPhys,hMem,hWeak⟩ :=
    exists_crossoverSourceCompact_jointChart k hk hT hqMax₀ hqMax hR
      (show 0 < Real.pi / ((k : ℝ) + 1) by positivity) zero_lt_one L t q ht ht₀ hTime' hq
  let ξ j (x : Ω j) := ginibreCyclicCoordinateMatrix (X j x)
  have hξ (j : ℕ) (x : Ω j) (i : Fin (L j + 1)) : (ξ j x i).IsHermitian :=
    isHermitian_ginibreCyclicCoordinateMatrix (X j x) i
  let γ j (x : Ω j) := crossoverCompactDecodedChartIncrements (X j x)
  have hγ (j : ℕ) : Measurable (γ j) := measurable_crossoverCompactDecodedChartIncrements.comp (hX j)
  obtain ⟨δ₁,B₁,hδ₁,hB₁,hMom'⟩ := hMom hm₀.le hm hC.le
  have hMom₄₀ : ∃ K ≥ (0 : ℝ), ∀ t : ℝ, 0 < t → t ≤ 1 →
      let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
      MemLp ζ 40 η ∧ eLpNorm ζ 40 η ≤ ENNReal.ofReal (K * Real.sqrt t) := by
    simpa only [Nat.cast_ofNat] using hLogMom 40 (by decide)
  obtain ⟨δ₂,hδ₂,hδ₂',hOrbital'⟩ := hOrbital hT hm₀.le hm hC hδ₀ l hl t W q ht ht₀ hW
    hTime hWidth hHeatScale hq ζ hζM hHerm hLog hMom₄₀ X hX
    (fun j x i ↦ (hRad j x i).trans ((min_le_right _ _).trans (min_le_left _ _)))
    hTr hMem P hP hWeak
  obtain ⟨δ₃,B₃,hδ₃,_,hB₃,hWeight⟩ := exists_eventually_integral_sq_crossoverCompactChartLikelihood_le
    k hk hT hqMax₀ hqMax hm₀.le hm hC hδ₀ L t W q ht ht₀ hW hTime' hL hWidth hHeatScale hq
    ζ hζM hHerm hLog X hX hTr hMem
  let δ := min δ₁ (min δ₂ δ₃)
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  have hδ₀' : δ ≤ δ₀ := ((min_le_right _ _).trans (min_le_left _ _)).trans hδ₂'
  refine ⟨δ,ζ,X,hδ,(fun x hx ↦ (hLog x (hx.trans_le hδ₀')).1),hζM,hX,(fun j x i ↦ (hRad j x i).trans hRM),hTr,?_⟩
  intro δ' hδ' hδ'₀ u₀ γ' U E w F O
  let A₀ j : Set (Ω j) := {x | ∀ i, ginibreAngularStepEnergy (x i) < δ'}
  have hδ₁' : δ' ≤ δ₁ := hδ'₀.trans (min_le_left _ _)
  have hδ₂'' : δ' ≤ δ₂ := hδ'₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₃' : δ' ≤ δ₃ := hδ'₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδLog : δ' ≤ δ₀ := hδ'₀.trans hδ₀'
  have hE (j : ℕ) : MeasurableSet (E j) := by
    have hEq : E j = (⋂ i : Fin (L j+1), {x : Ω j | ginibreAngularStepEnergy (x i) < δ'}) ∩
      {x | ginibreOrderedFinProduct x = 1} := by ext x; simp [E]
    rw [hEq]
    apply MeasurableSet.inter
    · apply MeasurableSet.iInter
      intro i
      exact measurableSet_lt (measurable_ginibreAngularStepEnergy.comp (measurable_pi_apply i)) measurable_const
    · change MeasurableSet ((ginibreOrderedFinProduct : Ω j → G[k]) ⁻¹' {1})
      exact measurable_ginibreOrderedFinProduct (L j + 1) (measurableSet_singleton 1)
  have hClosed (j : ℕ) : ∀ᵐ x ∂ν j, x ∈ E j → ginibreOrderedFinProduct (γ' j x) = 1 :=
    .of_forall fun x hx ↦ hClosure (L j) (q j) (hq j) (X j x)
      (fun i ↦ (hRad j x i).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) ζ x (fun _ ↦ hHerm _)
      (fun i ↦ (hLog _ ((hx.1 i).trans_le hδLog)).2) (hTr j x) hx.2
  let Rlog j := (C / (1-m)) * crossoverCompactMovingLogRadius (t j)
  have hRlog₀ (j : ℕ) : 0 ≤ Rlog j :=
    mul_nonneg (div_nonneg hC.le (sub_pos.mpr hm).le) (crossoverCompactMovingLogRadius_pos (ht j)).le
  have hRlog : Tendsto Rlog atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_crossoverCompactMovingLogRadius_zero t ht₀).const_mul (C/(1-m))
  have hRlog₃ : Tendsto (fun j ↦ (L j + 1 : ℝ) * (Rlog j)^3) atTop (𝓝 0) := by
    have h := (tendsto_crossoverCompactMovingLogRadius_cube_zero (fun j ↦ L j + 1) t ht ht₀
      (by simpa only [Nat.cast_add, Nat.cast_one] using hTime')).const_mul ((C / (1-m))^3)
    simpa only [Rlog, mul_pow, Nat.cast_add, Nat.cast_one, zero_mul, mul_assoc, mul_left_comm, mul_comm] using h
  obtain ⟨K,hK,hLog₄₀⟩ := hMom₄₀
  have hTube := tendsto_measureReal_crossoverSourceCompact_decodedMaxLog k hT hm₀.le hm hC.le
    l t ht ht₀ hTime ζ hζM hK hLog₄₀ ξ hMem
  let J := max A (max B 2)
  have hJ : 0 ≤ J := hA.trans (le_max_left _ _)
  have hCrest : ∀ᶠ j in atTop, ‖s j‖ ≤ 2 := by
    have h := hQuad'.norm.eventually_le_const (show ‖(1 : ℂ)‖ < 2 by simp)
    exact h
  have hCoeff : ∀ᶠ j in atTop, ‖c j‖ ≤ J ∧ ‖z j * (e j : ℂ)‖ ≤ J ∧ ‖s j‖ ≤ J := by
    filter_upwards [hc,hMu',hWide.eventually_ge_atTop (k : ℝ),hCrest] with j hCenter hMul hRank hS
    have hn : ‖z j * (e j : ℂ)‖ = (W j - (k : ℝ)) * e j := by
      unfold z
      rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (sub_nonneg.mpr hRank) (inv_nonneg.mpr (Real.sqrt_nonneg _)))]
    exact ⟨hCenter.trans (le_max_left _ _), (hn.trans_le hMul).trans ((le_max_left _ _).trans (le_max_right _ _)),
      hS.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hLinear := tendsto_measureReal_norm_crossoverSourceCompactDecodedLinear_gt_anchored
    k hk hT hqMax₀ hqMax hm₀.le hm hC l hl t ht ht₀ hTime q hq ζ hζM hHerm hConj hLogMom
    ξ hPhys hMem γ hγ P hP hWeak u₀ (Matrix.diagonal d) hd c (fun j ↦ z j * (e j : ℂ)) J hJ
      (hCoeff.mono fun _ h ↦ ⟨h.1,h.2.1⟩)
  have hProbS := tendsto_measureReal_norm_crossoverSourceCompactRadialExponent_sub_gt_anchored ν hk d hd u₀ L hL E ξ hξ
    Rlog hRlog₀ hRlog hRlog₃ hTube c z e hJ hCoeff O hClosed
  have hProbS' : ∀ ε > 0, Tendsto (fun j ↦ (ν j).real {x | x∈E j ∧ ε < ‖F j x - s j * O j x‖}) atTop (𝓝 0) := by
    apply hProbS
    · intro ε hε
      refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun _ ↦ ?_) (hLinear ε hε)
      exact measureReal_mono (fun _ h ↦ h.2) (measure_ne_top _ _)
    · intro ε hε
      refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun j ↦ ?_)
        (hOrbital' δ' hδ' hδ₂'' u₀ (Matrix.diagonal d) ε hε).1
      exact measureReal_mono (fun _ h ↦ ⟨h.1.1,h.2⟩) (measure_ne_top _ _)
  let K₀ := open scoped Matrix.Norms.L2Operator in
    (k : ℝ) * ‖Matrix.diagonal d‖^2 * (‖crossoverSourceCompactMatrixDecode k‖ * Real.sqrt k)^2
  have hK₀ (j : ℕ) (x : Ω j) : ‖O j x‖ ≤ K₀ := by
    open scoped Matrix.Norms.L2Operator in
    change ‖O j x‖ ≤ (k : ℝ) * ‖Matrix.diagonal d‖^2 *
      (‖crossoverSourceCompactMatrixDecode k‖ * Real.sqrt k)^2
    exact norm_crossoverSourceCompactAnchoredOrbitalExponent_le_of_norm u₀ (Matrix.diagonal d) _
      (norm_crossoverCompactBridgeInterpolatedPath_le (γ j x))
  have hProb : ∀ ε > 0, Tendsto (fun j ↦ (ν j).real {x | x∈E j ∧ ε < ‖F j x - O j x‖}) atTop (𝓝 0) := by
    intro ε hε
    have hS : Tendsto (fun j ↦ ‖s j - 1‖ * K₀) atTop (𝓝 0) := by
      have h := ((hQuad'.sub_const (1:ℂ)).norm).mul_const K₀
      simpa only [sub_self,norm_zero,zero_mul,Function.comp_apply] using h
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ (hProbS' (ε/2) (half_pos hε))
    filter_upwards [hS.eventually_le_const (half_pos hε)] with j hj
    refine measureReal_mono (fun x hx ↦ ⟨hx.1, ?_⟩) (measure_ne_top _ _)
    have hDiff : ‖(s j - 1) * O j x‖ ≤ ε/2 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hK₀ j x) (norm_nonneg _)).trans hj
    by_contra hn
    have hAll : ‖F j x - O j x‖ ≤ ε := by
      rw [show F j x - O j x = (F j x - s j * O j x) + (s j - 1) * O j x by ring]
      exact (norm_add_le _ _).trans ((add_le_add (le_of_not_gt hn) hDiff).trans_eq (add_halves _))
    exact (not_lt_of_ge hAll) hx.2
  have hMeasF (j : ℕ) : Measurable (F j) := by
    have hU : Measurable (U j) := measurable_pi_iff.mpr fun i ↦
      measurable_const.mul ((measurable_ginibreGroupIntervalProduct _ 0 i.val).comp (hγ j))
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro i _
    have hTrace : Measurable (Matrix.trace : M[k] → ℂ) := continuous_id.matrix_trace.measurable
    exact (hTrace.comp ((measurable_ginibreRingRadialShift _ i).comp hU)).sub
      (hTrace.comp ((measurable_ginibreRingRadialShift _ i).comp hU))
  have hMeasO (j : ℕ) : Measurable (O j) :=
    (continuous_crossoverSourceCompactAnchoredOrbitalExponent u₀ _).measurable.comp
      ((measurable_crossoverCompactBridgeInterpolatedPath _).comp (hγ j))
  obtain ⟨hA₀,hSq₀⟩ := hWeight δ' hδ' hδ₃'
  let w₀ j := (A₀ j).indicator (fun x : Ω j ↦ Real.exp
    (crossoverCompactChartLogAmplitude (t j) (W j) (q j) (X j x) (ζ ∘ x) x))
  have hWE (j : ℕ) : w j =ᵐ[ν j] w₀ j := by
    filter_upwards [ae_ginibreSpectralHeatBridge_product_one k (t j) (L j)] with x hx
    by_cases h : x ∈ A₀ j
    · have he : x ∈ E j := ⟨h,hx⟩
      simp only [w,w₀,Set.indicator_of_mem he,Set.indicator_of_mem h]
    · have he : x ∉ E j := fun he ↦ h he.1
      simp only [w,w₀,Set.indicator_of_notMem he,Set.indicator_of_notMem h]
  have hSq : ∀ᶠ j in atTop, Integrable (fun x ↦ (w j x)^2) (ν j) ∧
      (∫ x, (w j x)^2 ∂ν j) ≤ B₃ := by
    filter_upwards [hSq₀] with j hj
    have hh : (fun x ↦ (w j x)^2) =ᵐ[ν j] (fun x ↦ (w₀ j x)^2) :=
      (hWE j).mono fun _ h ↦ congrArg (fun x : ℝ ↦ x^2) h
    exact ⟨hj.1.congr hh.symm, (integral_congr_ae hh).le.trans hj.2⟩
  have hw (j : ℕ) : Measurable (w j) := by
    apply Measurable.indicator _ (hE j)
    apply Measurable.exp
    exact measurable_crossoverCompactChartLogAmplitude_comp (t j) (W j) (q j) (X j) (fun x ↦ ζ ∘ x)
      id (hX j) (measurable_pi_iff.mpr fun _ ↦ hζM.comp (measurable_pi_apply _)) measurable_id (hTr j)
  have hw₀ (j : ℕ) (x : Ω j) : 0 ≤ w j x := by
    by_cases hx : x ∈ E j
    · simp only [w, Set.indicator_of_mem hx, Real.exp_nonneg]
    · simp only [w, Set.indicator_of_notMem hx, le_refl]
  have hFourth := hMom' δ' hδ' hδ₁' ζ hHerm hζ (fun u hu ↦ (hLog u (hu.trans_le hδLog)).2) X
    (fun j x i ↦ (hRad j x i).trans (min_le_left _ _)) hTr hMem u₀
  have hErr := tendsto_integral_weighted_crossoverSource_exp_sub_zero ν w hw hw₀ E hE F O hMeasF hMeasO
    hB₃.le hB₁.le hSq hFourth (fun j x _ ↦ hK₀ j x) hProb
  let aF j := (E j).indicator (fun x ↦ Complex.exp (F j x))
  let aO j := (E j).indicator (fun x ↦ Complex.exp (O j x))
  have hI : ∀ᶠ j in atTop,Integrable (w j) (ν j) ∧
      Integrable (fun x ↦ w j x*‖aF j x‖) (ν j) := by
    filter_upwards [hSq,hFourth] with j hWj hFj
    have hw₂ : MemLp (w j) 2 (ν j) := (memLp_two_iff_integrable_sq (hw j).aestronglyMeasurable).mpr hWj.1
    let S (x : Ω j) := ‖(E j).indicator (fun x ↦ Complex.exp (F j x)) x‖
    let R (x : Ω j) := Real.exp (4 * (E j).indicator (fun x ↦ ‖F j x‖) x)
    have hS : Measurable S := ((Complex.continuous_exp.measurable.comp (hMeasF j)).indicator (hE j)).norm
    have hR : Measurable R := (((hMeasF j).norm.indicator (hE j)).const_mul 4).exp
    have hRI : Integrable R (ν j) := (lintegral_ofReal_ne_top_iff_integrable hR.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hFj)
    have hDom (x : Ω j) : (S x)^2 ≤ R x := by
      by_cases h : x∈E j
      · unfold S R
        rw [Set.indicator_of_mem h,Set.indicator_of_mem h,Complex.norm_exp,← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        norm_num only [Nat.cast_ofNat]
        linarith only [Complex.re_le_norm (F j x),norm_nonneg (F j x)]
      · simp only [S,Set.indicator_of_notMem h,norm_zero,zero_pow (by decide : (2:ℕ)≠0)]
        exact Real.exp_nonneg _
    have hSI : Integrable (fun x ↦ (S x)^2) (ν j) := hRI.mono' (hS.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hDom x)
    have hS₂ : MemLp S 2 (ν j) := (memLp_two_iff_integrable_sq hS.aestronglyMeasurable).mpr hSI
    exact ⟨hw₂.integrable (by norm_num),hw₂.integrable_mul hS₂⟩
  let Y j (x : Ω j) := crossoverCompactBridgeInterpolatedPath (L j) (γ' j x)
  have hY (j : ℕ) : Measurable (Y j) :=
    (measurable_crossoverCompactBridgeInterpolatedPath _).comp (hγ j)
  have hYLim : Tendsto (fun j ↦ ProbabilityMeasure.map
      (⟨ν j,inferInstance⟩ : ProbabilityMeasure (Ω j)) (Y j)) atTop (𝓝 P) := hWeak
  have haF (j : ℕ) : Measurable (aF j) := (Complex.continuous_exp.measurable.comp (hMeasF j)).indicator (hE j)
  have haO (j : ℕ) : Measurable (aO j) := (Complex.continuous_exp.measurable.comp (hMeasO j)).indicator (hE j)
  have hOBound (j : ℕ) (x : Ω j) : ‖aO j x‖ ≤ Real.exp K₀ := by
    by_cases hx : x∈E j
    · rw [show aO j x=Complex.exp (O j x) from Set.indicator_of_mem hx _,Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hK₀ j x))
    · rw [show aO j x=0 from Set.indicator_of_notMem hx _,norm_zero]
      exact Real.exp_nonneg _
  have hErr' : Tendsto (fun j ↦ ∫ x,w j x*‖aF j x-aO j x‖ ∂ν j) atTop (𝓝 0) := by
    refine hErr.congr fun j ↦ integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x∈E j
    · simp only [aF,aO,Set.indicator_of_mem hx]
    · simp only [aF,aO,Set.indicator_of_notMem hx,sub_zero]
  exact ⟨hI,exists_crossoverSourceCompact_absoluteTightness_of_weightedMean ν Y hY hYLim
    w hw hw₀ aF aO haF haO hB₃.le hOBound hSq hI hErr',hErr⟩

set_option maxHeartbeats 16000000 in
theorem exists_tendsto_integral_crossoverSourceCompact_actualAngularSource_on_radius_with_tightness
    (k : ℕ) (hk : 0 < k) (d : Fin k → ℂ) (hd : (Matrix.diagonal d).trace = 0)
    {T S qMax A τ : ℝ} (hT : 0 < T) (hqMax₀ : 0 ≤ qMax) (hqMax : qMax < 1)
    (hA : 0 ≤ A) (hτ : 0 < τ) {RMax : ℝ} (hRMax : 0 < RMax)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (t W q : ℕ → ℝ) (ht : ∀ j, 0 < t j) (ht₀ : Tendsto t atTop (𝓝 0))
    (hW : ∀ j, 0 < W j) (hWide : Tendsto W atTop atTop)
    (hTime : Tendsto (fun j ↦ (l j + 2 : ℝ) * t j) atTop (𝓝 T))
    (hRatio : Tendsto (fun j ↦ (l j + 2 : ℝ) / W j) atTop (𝓝 τ))
    (hWidth : Tendsto (fun j ↦ W j * t j) atTop (𝓝 S))
    (hHeatScale : ∀ j, W j * (1 - q j) / 3 = (2 * t j)⁻¹)
    (hq : ∀ j, q j ∈ Icc (0 : ℝ) qMax)
    (c : ℕ → ℂ) (hc : ∀ᶠ j in atTop, ‖c j‖ ≤ A) :
    let L j := 1 + l j
    let Ω j := Fin (L j + 1) → G[k]
    let ν j := ginibreSpectralHeatBridge k (t j) (L j)
    let p (j : ℕ) := (finRotate (L j + 1)).symm
    let a j := ginibreAngularIncrementWeight (q j)
    let e j := (Real.sqrt (W j * (L j + 1 : ℝ)))⁻¹
    ∃ (δ : ℝ) (ζ : G[k] → M[k]) (X : ∀ j, Ω j → V[k,L j]),
      0 < δ ∧
      (∀ v, ginibreAngularStepEnergy v < δ → ζ v = ginibreHermitianLogNear v.val) ∧
      Measurable ζ ∧ (∀ j, Measurable (X j)) ∧
      (∀ j x i, ‖ginibreCyclicCoordinateMatrix (X j x) i‖ ≤ RMax) ∧
      (∀ j x, ginibreCyclicCoordinateTransfer (p j) (a j) (1 - a j) (X j x) =
        ginibreCyclicCoordinateEncode (ζ ∘ x)) ∧
      ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ →
      let γ j (x : Ω j) := crossoverCompactDecodedChartIncrements (X j x)
      let U j (x : Ω j) (i : Fin (L j + 1)) := ginibreGroupIntervalProduct (γ j x) 0 i.val
      let E j : Set (Ω j) := {x | (∀ i, ginibreAngularStepEnergy (x i) < δ') ∧ ginibreOrderedFinProduct x = 1}
      let w j := (E j).indicator (fun x : Ω j ↦ Real.exp
        (crossoverCompactChartLogAmplitude (t j) (W j) (q j) (X j x) (ζ ∘ x) x))
      let F j (x : Ω j) := ((W j - k : ℝ) : ℂ) * ∑ i,
        ((ginibreRingRadialShift (fun v ↦ c j + (e j : ℂ) * d v) (U j x) i).trace -
          (ginibreRingRadialShift (fun _ ↦ c j) (U j x) i).trace)
      let O j (x : Ω j) := crossoverSourcePathIntegral (crossoverSourceCompactOrbitalReadout (Matrix.diagonal d)
        (crossoverSourceCompactPathDecode (crossoverCompactBridgeInterpolatedPath (L j) (γ j x))))
      (∀ᶠ j in atTop, Integrable (w j) (ν j) ∧
        Integrable (fun x ↦ w j x * ‖(E j).indicator (fun x ↦ Complex.exp (F j x)) x‖) (ν j)) ∧
      (∃ M≥0,
        (∀ᶠ j in atTop,(∫ x,w j x*‖(E j).indicator (fun x ↦ Complex.exp (F j x)) x‖ ∂ν j)≤M) ∧
        ∀ ε>0,∃ K : Set C(unitInterval,EuclideanSpace ℂ (Fin k×Fin k)),IsCompact K ∧
          ∀ᶠ j in atTop,
            (∫ x in (fun x ↦ crossoverCompactBridgeInterpolatedPath (L j) (γ j x)) ⁻¹' Kᶜ,
              w j x*‖(E j).indicator (fun x ↦ Complex.exp (F j x)) x‖ ∂ν j)≤ε) ∧
      Tendsto (fun j ↦ ∫ x, w j x * ‖(E j).indicator
        (fun x ↦ Complex.exp (F j x) - Complex.exp (O j x)) x‖ ∂ν j) atTop (𝓝 0) := by
  intro L Ω ν p a e
  obtain ⟨δ,ζ,X,hδ,hLog,hζ,hX,hRad,hTr,h⟩ :=
    exists_tendsto_integral_crossoverSourceCompact_actualAngularSource_on_radius_with_tightness_anchored
      k hk d hd hT hqMax₀ hqMax hA hτ hRMax l hl t W q ht ht₀ hW hWide hTime hRatio
      hWidth hHeatScale hq c hc
  refine ⟨δ,ζ,X,hδ,hLog,hζ,hX,hRad,hTr,?_⟩
  intro δ' hδ' hδ'₀
  simpa only [one_mul,crossoverSourceCompactAnchoredOrbitalExponent_one,crossoverSourceCompactOrbitalExponent] using
    h δ' hδ' hδ'₀ 1

set_option maxHeartbeats 5500000 in
theorem exists_tendsto_integral_crossoverSourceCompact_actualAngularSource_on_radius
    (k : ℕ) (hk : 0 < k) (d : Fin k → ℂ) (hd : (Matrix.diagonal d).trace = 0)
    {T S qMax A τ : ℝ} (hT : 0 < T) (hqMax₀ : 0 ≤ qMax) (hqMax : qMax < 1)
    (hA : 0 ≤ A) (hτ : 0 < τ) {RMax : ℝ} (hRMax : 0 < RMax)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (t W q : ℕ → ℝ) (ht : ∀ j, 0 < t j) (ht₀ : Tendsto t atTop (𝓝 0))
    (hW : ∀ j, 0 < W j) (hWide : Tendsto W atTop atTop)
    (hTime : Tendsto (fun j ↦ (l j + 2 : ℝ) * t j) atTop (𝓝 T))
    (hRatio : Tendsto (fun j ↦ (l j + 2 : ℝ) / W j) atTop (𝓝 τ))
    (hWidth : Tendsto (fun j ↦ W j * t j) atTop (𝓝 S))
    (hHeatScale : ∀ j, W j * (1 - q j) / 3 = (2 * t j)⁻¹)
    (hq : ∀ j, q j ∈ Icc (0 : ℝ) qMax)
    (c : ℕ → ℂ) (hc : ∀ᶠ j in atTop, ‖c j‖ ≤ A) :
    let L j := 1 + l j
    let Ω j := Fin (L j + 1) → G[k]
    let ν j := ginibreSpectralHeatBridge k (t j) (L j)
    let p (j : ℕ) := (finRotate (L j + 1)).symm
    let a j := ginibreAngularIncrementWeight (q j)
    let e j := (Real.sqrt (W j * (L j + 1 : ℝ)))⁻¹
    ∃ (δ : ℝ) (ζ : G[k] → M[k]) (X : ∀ j, Ω j → V[k,L j]),
      0 < δ ∧
      (∀ v, ginibreAngularStepEnergy v < δ → ζ v = ginibreHermitianLogNear v.val) ∧
      Measurable ζ ∧ (∀ j, Measurable (X j)) ∧
      (∀ j x i, ‖ginibreCyclicCoordinateMatrix (X j x) i‖ ≤ RMax) ∧
      (∀ j x, ginibreCyclicCoordinateTransfer (p j) (a j) (1 - a j) (X j x) =
        ginibreCyclicCoordinateEncode (ζ ∘ x)) ∧
      ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ →
      let γ j (x : Ω j) := crossoverCompactDecodedChartIncrements (X j x)
      let U j (x : Ω j) (i : Fin (L j + 1)) := ginibreGroupIntervalProduct (γ j x) 0 i.val
      let E j : Set (Ω j) := {x | (∀ i, ginibreAngularStepEnergy (x i) < δ') ∧ ginibreOrderedFinProduct x = 1}
      let w j := (E j).indicator (fun x : Ω j ↦ Real.exp
        (crossoverCompactChartLogAmplitude (t j) (W j) (q j) (X j x) (ζ ∘ x) x))
      let F j (x : Ω j) := ((W j - k : ℝ) : ℂ) * ∑ i,
        ((ginibreRingRadialShift (fun v ↦ c j + (e j : ℂ) * d v) (U j x) i).trace -
          (ginibreRingRadialShift (fun _ ↦ c j) (U j x) i).trace)
      let O j (x : Ω j) := crossoverSourcePathIntegral (crossoverSourceCompactOrbitalReadout (Matrix.diagonal d)
        (crossoverSourceCompactPathDecode (crossoverCompactBridgeInterpolatedPath (L j) (γ j x))))
      (∀ᶠ j in atTop, Integrable (w j) (ν j) ∧
        Integrable (fun x ↦ w j x * ‖(E j).indicator (fun x ↦ Complex.exp (F j x)) x‖) (ν j)) ∧
      Tendsto (fun j ↦ ∫ x, w j x * ‖(E j).indicator
        (fun x ↦ Complex.exp (F j x) - Complex.exp (O j x)) x‖ ∂ν j) atTop (𝓝 0) := by
  intro L Ω ν p a e
  obtain ⟨δ,ζ,X,hδ,hζ,hζM,hXM,hNorm,hTr,hLimit⟩ :=
    exists_tendsto_integral_crossoverSourceCompact_actualAngularSource_on_radius_with_tightness
      k hk d hd hT hqMax₀ hqMax hA hτ hRMax l hl t W q ht ht₀ hW hWide hTime hRatio hWidth hHeatScale hq c hc
  refine ⟨δ,ζ,X,hδ,hζ,hζM,hXM,hNorm,hTr,fun ε hε hε₀ ↦ ?_⟩
  obtain ⟨hI,_,hErr⟩ := hLimit ε hε hε₀
  exact ⟨hI,hErr⟩

set_option maxHeartbeats 5500000 in
theorem exists_tendsto_integral_crossoverSourceCompact_actualAngularSource
    (k : ℕ) (hk : 0 < k) (d : Fin k → ℂ) (hd : (Matrix.diagonal d).trace = 0)
    {T S qMax A τ : ℝ} (hT : 0 < T) (hqMax₀ : 0 ≤ qMax) (hqMax : qMax < 1)
    (hA : 0 ≤ A) (hτ : 0 < τ)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (t W q : ℕ → ℝ) (ht : ∀ j, 0 < t j) (ht₀ : Tendsto t atTop (𝓝 0))
    (hW : ∀ j, 0 < W j) (hWide : Tendsto W atTop atTop)
    (hTime : Tendsto (fun j ↦ (l j + 2 : ℝ) * t j) atTop (𝓝 T))
    (hRatio : Tendsto (fun j ↦ (l j + 2 : ℝ) / W j) atTop (𝓝 τ))
    (hWidth : Tendsto (fun j ↦ W j * t j) atTop (𝓝 S))
    (hHeatScale : ∀ j, W j * (1 - q j) / 3 = (2 * t j)⁻¹)
    (hq : ∀ j, q j ∈ Icc (0 : ℝ) qMax)
    (c : ℕ → ℂ) (hc : ∀ᶠ j in atTop, ‖c j‖ ≤ A) :
    let L j := 1 + l j
    let Ω j := Fin (L j + 1) → G[k]
    let ν j := ginibreSpectralHeatBridge k (t j) (L j)
    let p (j : ℕ) := (finRotate (L j + 1)).symm
    let a j := ginibreAngularIncrementWeight (q j)
    let e j := (Real.sqrt (W j * (L j + 1 : ℝ)))⁻¹
    ∃ (δ : ℝ) (ζ : G[k] → M[k]) (X : ∀ j, Ω j → V[k,L j]),
      0 < δ ∧
      (∀ v, ginibreAngularStepEnergy v < δ → ζ v = ginibreHermitianLogNear v.val) ∧
      Measurable ζ ∧ (∀ j, Measurable (X j)) ∧
      (∀ j x, ginibreCyclicCoordinateTransfer (p j) (a j) (1 - a j) (X j x) =
        ginibreCyclicCoordinateEncode (ζ ∘ x)) ∧
      ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ →
      let γ j (x : Ω j) := crossoverCompactDecodedChartIncrements (X j x)
      let U j (x : Ω j) (i : Fin (L j + 1)) := ginibreGroupIntervalProduct (γ j x) 0 i.val
      let E j : Set (Ω j) := {x | (∀ i, ginibreAngularStepEnergy (x i) < δ') ∧ ginibreOrderedFinProduct x = 1}
      let w j := (E j).indicator (fun x : Ω j ↦ Real.exp
        (crossoverCompactChartLogAmplitude (t j) (W j) (q j) (X j x) (ζ ∘ x) x))
      let F j (x : Ω j) := ((W j - k : ℝ) : ℂ) * ∑ i,
        ((ginibreRingRadialShift (fun v ↦ c j + (e j : ℂ) * d v) (U j x) i).trace -
          (ginibreRingRadialShift (fun _ ↦ c j) (U j x) i).trace)
      let O j (x : Ω j) := crossoverSourcePathIntegral (crossoverSourceCompactOrbitalReadout (Matrix.diagonal d)
        (crossoverSourceCompactPathDecode (crossoverCompactBridgeInterpolatedPath (L j) (γ j x))))
      Tendsto (fun j ↦ ∫ x, w j x * ‖(E j).indicator
        (fun x ↦ Complex.exp (F j x) - Complex.exp (O j x)) x‖ ∂ν j) atTop (𝓝 0) := by
  intro L Ω ν p a e
  obtain ⟨δ,ζ,X,hδ,hζ,hζM,hXM,_,hTr,hLimit⟩ :=
    exists_tendsto_integral_crossoverSourceCompact_actualAngularSource_on_radius k hk d hd
      hT hqMax₀ hqMax hA hτ zero_lt_one l hl t W q ht ht₀ hW hWide hTime hRatio hWidth hHeatScale hq c hc
  exact ⟨δ,ζ,X,hδ,hζ,hζM,hXM,hTr,fun δ' hδ' hδ'₀ ↦ (hLimit δ' hδ' hδ'₀).2⟩

end NHBandPoisson
