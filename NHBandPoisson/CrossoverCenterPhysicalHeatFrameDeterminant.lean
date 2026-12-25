module

public import NHBandPoisson.CrossoverCenterPhysicalChartComplement

public import NHBandPoisson.CrossoverCenterPhysicalLeftDeterminantLimit
public import NHBandPoisson.CrossoverCenterPhysicalJointDeterminant
public import NHBandPoisson.CrossoverCompactBridgeExit
public import NHBandPoisson.GinibreSpectralBridgeClosedSupport

/-! The product of the conditioned positive and compact heat references
has the signed center edge determinant limit at the critical width. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology Matrix.Norms.Operator ENNReal

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary (Fin (k+1))
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "X[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "V[" k "," l "]" => (J[l]×(Fin (k+1)×Fin (k+1))→ℝ)
local notation "Pair[" l "," k "]" => (Fin l→X[k])×(J[l]→X[k])

set_option maxHeartbeats 10800000 in
theorem exists_tendsto_measureReal_crossoverCenterPhysicalHeatFrameDeterminant_signed
    (k : ℕ) (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (W : ℕ→ℝ)
    (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) :
    let Ω n := J[l n]→G[k]
    let t n := 3/(2*W n)
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    let ρ n := crossoverHierarchicalFrameCoupling (l n) 0 (W n) (k+1)
    let μ n := (ν n).prod (ρ n)
    let c := Complex.exp ((-τ*(k+1:ℝ)^3/2:ℝ):ℂ)
    ∃ (δ : ℝ) (ζ : G[k]→M[k]) (Z : ∀ n,Ω n→V[k,l n]),
      0<δ ∧ Measurable ζ ∧ (∀ n,Measurable (Z n)) ∧
      (∀ u,(ζ u).IsHermitian) ∧
      (∀ u, ginibreAngularStepEnergy u<δ → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ n (ω : Ω n), let p := (finRotate (l n+1)).symm
        let a := ginibreAngularIncrementWeight 0
        ginibreCyclicCoordinateTransfer p a (1-a) (Z n ω)=ginibreCyclicCoordinateEncode (ζ ∘ ω)) ∧
      (∃ m A : ℝ,0≤m ∧ m<1 ∧ 0<A ∧ ∀ n (ω : Ω n) i,
        ‖ginibreCyclicCoordinateMatrix (Z n ω) i‖≤
          A*ginibreGeometricMemory (finRotate (l n+1)).symm m (fun j ↦ ‖ζ (ω j)‖) i) ∧
      Tendsto (fun n ↦ (ν n).real {ω | ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (Z n ω))≠1})
        atTop (𝓝 0) ∧
      (∃ S : ℕ→ℝ,(∀ n,0≤S n) ∧ Tendsto S atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (μ n).real (crossoverCenterPhysicalChartComplement
          (fun z : Ω n×Pair[l n,k] ↦ Z n z.1) (fun z ↦ z.2.1) (S n))) atTop (𝓝 0)) ∧
      (∀ e>0, Tendsto (fun n ↦ (μ n).real {z : Ω n×Pair[l n,k] |
        ∃ hZ : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (Z n z.1))=1,
          e<‖crossoverCenterPhysicalEdgeRatio (ginibreFrameCloseCoordinates z.2.1)
              (ginibreCyclicCoordinateMatrix (Z n z.1))-
            (-1:ℂ)^(((k+1:ℕ):ℤ)*crossoverSourceCircleLoopWinding
              (crossoverSourceCompactDecodedTraceLoop (Z n z.1) hZ))*c‖}) atTop (𝓝 0)) ∧
      (∀ a : ∀ n,Ω n→G[k],∀ e>0,Tendsto (fun n ↦ (μ n).real {z : Ω n×Pair[l n,k] |
        e<‖crossoverCenterPhysicalEdgeRatioPhaseRemoved (ginibreFrameCloseCoordinates z.2.1)
          (crossoverCenterPhysicalAngularLog (a n z.1) (Z n z.1))-c‖}) atTop (𝓝 0)) := by
  intro Ω t ν ρ μ c
  let T := 3*τ/2
  have hT : 0<T := by unfold T; positivity
  have ht (n : ℕ) : 0<t n := div_pos (by norm_num) (mul_pos (by norm_num) (hW n))
  have ht₀ : Tendsto t atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hWidth).const_mul (3/2)
    simp only [Function.comp_apply,mul_zero] at h
    refine h.congr fun n ↦ ?_
    change 3/2*(W n)⁻¹=3/(2*W n)
    field_simp [(hW n).ne']
  have hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T) := by
    have h := hRatio.const_mul (3/2)
    change Tendsto (fun n ↦ (3/2)*((l n+1:ℝ)/W n)) atTop (𝓝 ((3/2)*τ)) at h
    rw [show (3/2)*τ=T by unfold T; ring] at h
    refine h.congr fun n ↦ ?_
    change (3/2)*((l n+1:ℝ)/W n)=(l n+1:ℝ)*(3/(2*W n))
    field_simp [(hW n).ne']
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge (k+1) (ht n) (l n)
  let : ∀ n,IsProbabilityMeasure (ρ n) := fun n ↦ isProbabilityMeasure_crossoverHierarchicalFrameCoupling
    (l n) 0 (W n)
    (ginibreCyclicComplexRowCovariance_bounds (q:=0) (δ:=1) le_rfl zero_lt_one (by norm_num) (hW n) (l n)).1
    (k+1)
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure ((ν n).prod (ρ n)))
  let : ∀ n,IsFiniteMeasure (μ n) := fun n ↦ inferInstance
  obtain ⟨δ,ζ,Z,hδ,hζ,hZ,hHerm,hLog,hTr,⟨m,A,hm₀,hm,hA,hMem⟩,hClosed,_,_,
    ⟨B,hB,hZeta⟩,⟨R,hR,hR₀,_,hExit⟩,hAng⟩ :=
    exists_tendsto_measureReal_crossoverCenterAngularNonlinearDeterminant_withMemoryAndMoments
      (k+1) (by omega) hT l t ht ht₀ hTime hl
  let Y n (ω : Ω n) := ginibreCyclicCoordinateMatrix (Z n ω)
  have hY (n : ℕ) : Measurable (Y n) := measurable_crossoverCenterAngularChartMatrix (hZ n)
  let C := (A/(1-m))^2*B
  have hC : 0≤C := mul_nonneg (sq_nonneg _) hB
  have hEnergy : ∀ᶠ n in atTop,
      (Integrable (fun ω ↦ ∑ i,‖Y n ω i‖^2) (ν n) ∧
        (∫ ω,∑ i,‖Y n ω i‖^2 ∂ν n)≤C) ∧
      (Integrable (fun ω ↦ ∑ i,((Y n ω i).trace.re)^2) (ν n) ∧
        (∫ ω,∑ i,((Y n ω i).trace.re)^2 ∂ν n)≤(k+1:ℝ)^2*C) := by
    filter_upwards [hZeta] with n hn
    simpa only [Nat.cast_add,Nat.cast_one] using
      integral_crossoverCenterAngularChartEnergy_le (ν n) (Y n) (hY n) (fun ω i ↦ ‖ζ (ω i)‖)
        (fun _ _ ↦ norm_nonneg _) hm₀ hm hA.le (hMem n) hn.1 hn.2
  obtain ⟨S,hS₀,hS,hClip,hRem⟩ := exists_tendsto_measureReal_crossoverCenterPhysicalJointRemainder
    ν k l hl W hW hWidth hτ hRatio Y R hR hR₀ hExit (hEnergy.mono fun _ hn ↦ hn.1)
  let a : ℂ := ((-5*T*(k+1:ℝ)^3/24:ℝ):ℂ)
  let p : ℂ := ((-3*τ*(k+1:ℝ)^3/16:ℝ):ℂ)
  have hAng' : ∀ e>0, Tendsto (fun n ↦ (ν n).real
      {ω | e<‖crossoverCenterAngularQuadraticCoefficient (Y n ω)-a‖}) atTop (𝓝 0) := by
    simpa only [Y,a,Nat.cast_add,Nat.cast_one] using hAng
  have hQuadratic (e : ℝ) (he : 0<e) : Tendsto (fun n ↦ (μ n).real
      {z : Ω n×Pair[l n,k] | e<‖crossoverCenterPhysicalTraceLogQuadratic
        (ginibreFrameCloseCoordinates z.2.1) (Y n z.1)-(p+a)‖}) atTop (𝓝 0) :=
    tendsto_measureReal_crossoverCenterPhysicalJointQuadratic_norm_gt ν k l hl W hW hWidth hRatio Y hY
      (fun n ω i ↦ isHermitian_ginibreCyclicCoordinateMatrix (Z n ω) i)
      (mul_nonneg (sq_nonneg _) hC) (hEnergy.mono fun _ hn ↦ hn.2) a hAng' he
  have hc : Complex.exp (p+a)=c := by
    unfold p a c
    rw [← Complex.ofReal_add]
    congr 2
    unfold T
    ring
  have hClosedRef : Tendsto (fun n ↦ (ν n).real
      {ω | ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (Z n ω))≠1}) atTop (𝓝 0) := by
    have hWindow : ∀ᶠ n in atTop,0<t n ∧ 1≤l n ∧ T/2≤(l n+1:ℝ)*t n ∧ (l n+1:ℝ)*t n≤2*T := by
      filter_upwards [hl.eventually_ge_atTop 1,hTime.eventually (Ioi_mem_nhds (half_lt_self hT)),
        hTime.eventually_le_const (show T<2*T by linarith)] with n hn hLow hHigh
      exact ⟨ht n,hn,hLow.le,hHigh⟩
    have hBad := tendsto_crossoverCompactBridge_exit_zero (k+1) (half_pos hT) (show T/2≤2*T by linarith)
      hδ l t ht₀ hWindow
    have hBad' := ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp hBad
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (show Tendsto (fun n ↦ (ν n).real {ω | ∃ i,δ≤ginibreAngularStepEnergy (ω i)}) atTop (𝓝 0) from hBad')
    have hNull : ν n {ω | ginibreOrderedFinProduct ω≠1}=0 :=
      ae_iff.mp (ae_ginibreSpectralHeatBridge_product_one (k+1) (t n) (l n))
    refine (measureReal_mono (s₂:={ω | ∃ i,δ≤ginibreAngularStepEnergy (ω i)}∪
      {ω | ginibreOrderedFinProduct ω≠1}) ?_).trans ((measureReal_union_le _ _).trans_eq ?_)
    · intro ω hω
      by_contra h
      have hStep (i : J[l n]) : ginibreAngularStepEnergy (ω i)<δ := lt_of_not_ge fun hi ↦ h (Or.inl ⟨i,hi⟩)
      have hp : ginibreOrderedFinProduct ω=1 := not_not.mp fun H ↦ h (Or.inr H)
      exact hω (hClosed n ω hStep hp)
    · rw [show (ν n).real {ω | ginibreOrderedFinProduct ω≠1}=0 from by simp only [Measure.real,hNull,ENNReal.toReal_zero],
        add_zero]
  have hChart : Tendsto (fun n ↦ (μ n).real (crossoverCenterPhysicalChartComplement
      (fun z : Ω n×Pair[l n,k] ↦ Z n z.1) (fun z ↦ z.2.1) (S n))) atTop (𝓝 0) := by
    have hLim := hClosedRef.add hClip
    rw [add_zero] at hLim
    apply squeeze_zero (fun _ ↦ measureReal_nonneg) ?_ hLim
    intro n
    let R : Set (Ω n) := {ω | ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (Z n ω))≠1}
    let E : Set (Ω n×Pair[l n,k]) := {z | ∃ i,S n<crossoverCenterJointChartSize (Y n z.1) z.2 i}
    have hSub : crossoverCenterPhysicalChartComplement
        (fun z : Ω n×Pair[l n,k] ↦ Z n z.1) (fun z ↦ z.2.1) (S n) ⊆ (R×ˢuniv)∪E := by
      intro z hz
      rcases hz with h | ⟨i,hi | hi⟩
      · exact Or.inl ⟨h,mem_univ _⟩
      · exact Or.inr ⟨i,hi.trans_le (crossoverCenterJointChartSize_bounds (Y n z.1) z.2 i).2.1⟩
      · exact Or.inr ⟨i,hi.trans_le (crossoverCenterJointChartSize_bounds (Y n z.1) z.2 i).2.2.2.1⟩
    refine (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans_eq ?_)
    change ((ν n).prod (ρ n)).real (R×ˢuniv)+(μ n).real E=_
    rw [Measure.real,Measure.prod_prod,measure_univ,mul_one]
    rfl
  refine ⟨δ,ζ,Z,hδ,hζ,hZ,hHerm,hLog,hTr,⟨m,A,hm₀,hm,hA,hMem⟩,hClosedRef,⟨S,hS₀,hS,hChart⟩,?_,?_⟩
  · intro e he
    rw [← hc]
    exact tendsto_measureReal_crossoverCenterPhysicalEdgeRatio_signed μ k l hl
      (fun _ z ↦ z.2) (fun n z ↦ Z n z.1) S hS₀ hS (p+a) hClip hRem hQuadratic e he

  · intro a₀ e he
    rw [← hc]
    have hClosure : Tendsto (fun n ↦ (μ n).real {z : Ω n×Pair[l n,k] |
        ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (Z n z.1))≠1}) atTop (𝓝 0) := by
      refine hClosedRef.congr fun n ↦ ?_
      let E : Set (Ω n) := {ω | ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (Z n ω))≠1}
      have hEq : {z : Ω n×Pair[l n,k] |
          ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (Z n z.1))≠1}=
            E×ˢ(univ : Set Pair[l n,k]) := by ext z; simp [E]
      rw [hEq]
      change (ν n).real E=((ν n).prod (ρ n)).real (E×ˢuniv)
      rw [measureReal_prod_prod,probReal_univ,mul_one]
    exact tendsto_measureReal_crossoverCenterPhysicalEdgeRatioPhaseRemoved_leftLog μ k l hl
      (fun _ z ↦ z.2) (fun n z ↦ Z n z.1) (fun n z ↦ a₀ n z.1)
      S hS₀ hS (p+a) hClosure hClip hRem hQuadratic e he

end NHBandPoisson
