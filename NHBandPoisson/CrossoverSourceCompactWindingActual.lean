module

public import NHBandPoisson.CrossoverSourceCompactWindingTestLaw
public import NHBandPoisson.CrossoverSourceCompactJointChart
public import NHBandPoisson.CrossoverSourceCompactChartClosure
public import NHBandPoisson.CrossoverSourceCompactDecodedTube
public import NHBandPoisson.CrossoverCompactBridgeExit
public import NHBandPoisson.GinibreFlatAugmentedInverse
public import NHBandPoisson.GinibreMatrixNormComparison

/-! The compact spectral heat reference carries the determinant winding sign
of the decoded continuum loop on every sufficiently small regular chart. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ENNReal BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => C(unitInterval,EuclideanSpace ℂ (Fin k×Fin k))
local notation "V[" k "," l "]" => (Fin (l+1)×(Fin k×Fin k)→ℝ)

private theorem compactInterpolated_endpoints_of_closed {k l : ℕ}
    (x : Fin (l+1)→G[k]) (hx : ginibreOrderedFinProduct x=1) :
    crossoverCompactBridgeInterpolatedPath l x 0=crossoverCompactUnitaryEmbedding (1:G[k]) ∧
      crossoverCompactBridgeInterpolatedPath l x 1=crossoverCompactUnitaryEmbedding (1:G[k]) := by
  have h0 : crossoverGridEndpoint l 0=0 := by
    apply Subtype.ext
    change ((0:ℕ):ℝ)/(l+1:ℝ)=0
    simp
  have h1 : crossoverGridEndpoint l (Fin.last (l+1))=1 := by
    apply Subtype.ext
    change ((l+1:ℕ):ℝ)/(l+1:ℝ)=1
    rw [Nat.cast_add,Nat.cast_one,div_self (by positivity)]
  refine ⟨?_,?_⟩
  · rw [← h0,crossoverCompactBridgeInterpolatedPath_at_grid]
    unfold crossoverCompactBridgeGrid
    congr 1
  · rw [← h1,crossoverCompactBridgeInterpolatedPath_at_grid]
    unfold crossoverCompactBridgeGrid
    congr 1
    rw [Fin.val_last]
    unfold ginibreGroupIntervalProduct
    rw [dite_eq_left (le_rfl : l+1≤l+1)]
    have he : ginibreIntervalSlice x 0 (l+1) le_rfl=x ∘ Fin.cast (Nat.sub_zero _) := by
      funext i
      apply congrArg x
      apply Fin.ext
      exact zero_add _
    rw [he,ginibreOrderedFinProduct_cast,hx]

set_option maxHeartbeats 10000000 in
theorem exists_crossoverSourceCompact_actualWindingSign_on_regularChart
    (k : ℕ) (hk : 0<k) {T qMax RMax : ℝ}
    (hT : 0<T) (hqMax₀ : 0≤qMax) (hqMax : qMax<1) (hRMax : 0<RMax)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (t q : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+2:ℝ)*t n) atTop (𝓝 T))
    (hq : ∀ n,q n∈Icc (0:ℝ) qMax) :
    let L n := 1+l n
    let Ω n := Fin (L n+1)→G[k]
    let ν n := ginibreSpectralHeatBridge k (t n) (L n)
    ∃ (δ : ℝ) (ζ : G[k]→M[k]) (X : ∀ n,Ω n→V[k,L n])
      (B : ProbabilityMeasure P[k]),
      0<δ ∧ Measurable ζ ∧ (∀ n,Measurable (X n)) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<δ → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ n u i,‖ginibreCyclicCoordinateMatrix (X n u) i‖≤RMax) ∧
      (∀ n (u : Ω n),
        let p := (finRotate (L n+1)).symm
        let a := ginibreAngularIncrementWeight (q n)
        ginibreCyclicCoordinateTransfer p a (1-a) (X n u)=ginibreCyclicCoordinateEncode (ζ ∘ u)) ∧
      (∃ m C : ℝ,0≤m ∧ m<1 ∧ 0<C ∧
        ∀ n (u : Ω n) i,‖ginibreCyclicCoordinateMatrix (X n u) i‖≤
          C*ginibreGeometricMemory (finRotate (L n+1)).symm m (fun j ↦ ‖ζ (u j)‖) i) ∧
      (∀ᵐ p ∂(B:Measure P[k]),p∈crossoverSourceCompactBasedLoopSet k) ∧
      let Y n (u : Ω n) := crossoverCompactBridgeInterpolatedPath (L n)
        (crossoverCompactDecodedChartIncrements (X n u))
      let μ (n : ℕ) : ProbabilityMeasure (Ω n) :=
        ⟨ν n,isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) (L n)⟩
      Tendsto (fun n ↦ (μ n).map (Y n)) atTop (𝓝 B) ∧
      ∀ δ' : ℝ,0<δ' → δ'≤δ →
      let E n : Set (Ω n) := {u | (∀ i,ginibreAngularStepEnergy (u i)<δ') ∧
        ginibreOrderedFinProduct u=1}
      ∀ a : ℕ→ℂ, (∀ᶠ n in atTop,‖a n‖<1) →
      ∀ ε>0,Tendsto (fun n ↦ (ν n).real {u | u∈E n ∧ ε <
        ‖Complex.exp (ginibreFlatAngularTraceCoefficient (L n) k (a n)*(-Complex.I)*
          ∑ i,((ginibreCyclicCoordinateMatrix (X n u) i).trace.re:ℂ))-
          crossoverSourceCompactWindingSignTest k k (Y n u)‖}) atTop (𝓝 0) := by
  intro L Ω ν
  let : ∀ n, IsProbabilityMeasure (ν n) := fun n ↦
    isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) (L n)
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono
    (fun n ↦ by unfold L; omega) hl
  have hTime' : Tendsto (fun n ↦ (L n+1:ℝ)*t n) atTop (𝓝 T) := by
    convert hTime using 1
    funext n
    unfold L
    push_cast
    ring
  obtain ⟨R₀,hR₀,hClosure⟩ := exists_crossoverSourceCompactChart_closure k hqMax₀ hqMax
  obtain ⟨B,δ,m,C,ζ,X,hUnitary,hδ,_,hm₀,hm,hC,hζ,hHerm,_,_,hLog,hLogMom,
    hX,hRad,hTr,_,hMem,hWeak⟩ :=
    exists_crossoverSourceCompact_jointChart k hk hT hqMax₀ hqMax
      (lt_min hR₀ hRMax) zero_lt_one zero_lt_one L t q ht ht₀ hTime' hq
  let μ (n : ℕ) : ProbabilityMeasure (Ω n) := ⟨ν n,inferInstance⟩
  let γ n (u : Ω n) := crossoverCompactDecodedChartIncrements (X n u)
  let Y n (u : Ω n) := crossoverCompactBridgeInterpolatedPath (L n) (γ n u)
  let E (s : ℝ) (n : ℕ) : Set (Ω n) := {u | (∀ i,ginibreAngularStepEnergy (u i)<s) ∧
    ginibreOrderedFinProduct u=1}
  have hClosed (s : ℝ) (hs : s≤δ) (n : ℕ) (u : Ω n) (hu : u∈E s n) :
      ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (X n u))=1 :=
    hClosure (L n) (q n) (hq n) (X n u)
      (fun i ↦ (hRad n u i).trans (min_le_left _ _)) ζ u (fun i ↦ hHerm (u i))
      (fun i ↦ (hLog _ ((hu.1 i).trans_le hs)).2) (hTr n u) hu.2
  have hY : Tendsto (fun n ↦ (μ n).map (Y n)) atTop (𝓝 B) := by
    convert hWeak using 1
    funext n
    rfl
  have hYm (n : ℕ) : Measurable (Y n) :=
    (measurable_crossoverCompactBridgeInterpolatedPath _).comp
      (measurable_crossoverCompactDecodedChartIncrements.comp (hX n))
  let e := crossoverCompactUnitaryEmbedding (1:G[k])
  let S : Set P[k] := {p | p 0=e ∧ p 1=e}
  have hS : IsClosed S := (isClosed_eq (continuous_eval_const (0:unitInterval)) continuous_const).inter
    (isClosed_eq (continuous_eval_const (1:unitInterval)) continuous_const)
  have hCrit : ∀ᶠ n in atTop,0<t n ∧ 1≤L n ∧
      T/2≤(L n+1:ℝ)*t n ∧ (L n+1:ℝ)*t n≤2*T := by
    filter_upwards [hTime'.eventually_le_const (show T<2*T by linarith only [hT]),
      hTime'.eventually_const_le (half_lt_self hT)] with n hUpper hLower
    exact ⟨ht n,(by unfold L; omega),hLower,hUpper⟩
  have hExit := tendsto_crossoverCompactBridge_exit_zero k (half_pos hT)
    (show T/2≤2*T by linarith only [hT]) hδ L t ht₀ hCrit
  have hOut : Tendsto (fun n ↦ ((μ n).map (Y n):Measure P[k]) Sᶜ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hExit
      (.of_forall fun _ ↦ zero_le) (.of_forall fun n ↦ ?_)
    change (ν n).map (Y n) Sᶜ ≤ _
    rw [Measure.map_apply (hYm n) hS.measurableSet.compl]
    apply measure_mono_ae
    filter_upwards [ae_ginibreSpectralHeatBridge_product_one k (t n) (L n)] with u hu hOutside
    by_contra hNoExit
    have hGood : u∈E δ n := ⟨fun i ↦ lt_of_not_ge (fun hi ↦ hNoExit ⟨i,hi⟩),hu⟩
    exact hOutside (compactInterpolated_endpoints_of_closed (γ n u) (hClosed δ le_rfl n u hGood))
  have hEnd : ∀ᵐ p ∂(B:Measure P[k]),p∈S := by
    have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hY hS.isOpen_compl
    rw [hOut.liminf_eq] at h
    exact ae_iff.mpr (le_antisymm h zero_le)
  have hSupport : ∀ᵐ p ∂(B:Measure P[k]),p∈crossoverSourceCompactBasedLoopSet k :=
    hUnitary.and hEnd
  refine ⟨δ,ζ,X,B,hδ,hζ,hX,hHerm,hLog,
    (fun n u i ↦ (hRad n u i).trans (min_le_right _ _)),hTr,⟨m,C,hm₀.le,hm,hC,hMem⟩,hSupport,hY,?_⟩
  intro δ' _ hδ'₀ E' a ha
  have hG : ∀ᶠ n in atTop, IsUnit (ginibreFlatAugmentedSiteEdge (L n+1) (a n)).det := by
    filter_upwards [ha] with n hn
    have hGap : 0<1-‖a n‖^2 := by
      nlinarith only [mul_pos (sub_pos.mpr hn) (show 0<1+‖a n‖ by positivity)]
    exact (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le
      (L n) (a n) hGap le_rfl).1
  let ξ n (u : Ω n) := ginibreCyclicCoordinateMatrix (X n u)
  let r n := (C/(1-m))*crossoverCompactMovingLogRadius (t n)
  obtain ⟨K,hK,hMom⟩ := hLogMom 40 (by decide)
  have hTube := tendsto_measureReal_crossoverSourceCompact_decodedMaxLog k hT hm₀.le hm hC.le
    l t ht ht₀ hTime ζ hζ hK (by simpa only [Nat.cast_ofNat] using hMom) ξ hMem
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_crossoverCompactMovingLogRadius_zero t ht₀).const_mul (C/(1-m))
  have hTrace (ρ : ℝ) (hρ : 0<ρ) :
      Tendsto (fun n ↦ (ν n).real {u | u∈E' n ∧ ∃ i, ρ < |(ξ n u i).trace.re|})
        atTop (𝓝 0) := by
    have hkr : Tendsto (fun n ↦ (k:ℝ)*r n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hr.const_mul (k:ℝ)
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hTube
    filter_upwards [hkr.eventually_le_const hρ] with n hn
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro u ⟨_,i,hi⟩
    refine ⟨i,lt_of_not_ge fun hui ↦ ?_⟩
    have hBound : |(ξ n u i).trace.re| ≤ (k:ℝ)*‖ξ n u i‖ :=
      (Complex.abs_re_le_norm _).trans (norm_trace_le_card_mul_ginibreMatrixOperatorNorm _)
    exact (not_lt_of_ge ((hBound.trans (mul_le_mul_of_nonneg_left hui (by positivity))).trans hn)) hi
  exact tendsto_measureReal_crossoverSourceCompactFlatPhase_sub_windingSignTest_gt
    L hL a hG μ X hX E' (hClosed δ' hδ'₀) hSupport hY hTrace

end NHBandPoisson
