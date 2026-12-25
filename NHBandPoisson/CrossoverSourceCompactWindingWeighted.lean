module

public import NHBandPoisson.CrossoverSourceCompactWindingActual
public import NHBandPoisson.CrossoverSourceWeightedFourthMoment
public import NHBandPoisson.CrossoverCompactClippedLikelihoodMoment

/-! The winding sign replacement remains valid under regular chart weights
whose square integrals stay bounded. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "P[" k "]" => C(unitInterval,EuclideanSpace ℂ (Fin k×Fin k))
local notation "V[" k "," l "]" => (Fin (l+1)×(Fin k×Fin k)→ℝ)

/-- Exact extensive linear angular phase before passage to the path limit. -/
def crossoverSourceCompactFlatPhase {k l : ℕ} (a : ℂ) (X : V[k,l]) : ℂ :=
  Complex.exp (ginibreFlatAngularTraceCoefficient l k a*(-Complex.I)*
    ∑ i,((ginibreCyclicCoordinateMatrix X i).trace.re:ℂ))

theorem measurable_crossoverSourceCompactFlatPhase {k l : ℕ} (a : ℂ) :
    Measurable (crossoverSourceCompactFlatPhase (k:=k) (l:=l) a) := by
  unfold crossoverSourceCompactFlatPhase
  apply Complex.continuous_exp.measurable.comp
  refine Measurable.const_mul ?_ _
  apply Finset.measurable_sum
  intro i _
  have hTrace : Measurable (Matrix.trace : M[k]→ℂ) := continuous_id.matrix_trace.measurable
  have hMatrix : Measurable (fun X : V[k,l] ↦ ginibreCyclicCoordinateMatrix X i) :=
    ((ginibreHermitianCoordinateMap k).continuous.comp
      (ginibreAngularCoordinateSlice k i).continuous).measurable
  exact Complex.continuous_ofReal.measurable.comp
    (Complex.continuous_re.measurable.comp (hTrace.comp hMatrix))

theorem norm_crossoverSourceCompactFlatPhase {k l : ℕ} (a : ℂ) (X : V[k,l])
    (hG : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) :
    ‖crossoverSourceCompactFlatPhase a X‖=1 := by
  unfold crossoverSourceCompactFlatPhase
  rw [ginibreFlatAngularTraceCoefficient_eq_half k a hG,← Complex.ofReal_sum]
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

set_option maxHeartbeats 8500000 in
theorem tendsto_integral_crossoverSourceCompact_weightedFlatPhase_sub_signTest
    {k : ℕ} {l : ℕ→ℕ} (a : ℕ→ℂ)
    (hG : ∀ᶠ n in atTop,IsUnit (ginibreFlatAugmentedSiteEdge (l n+1) (a n)).det)
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (ν : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (ν n)]
    (X : ∀ n,Ω n→V[k,l n]) (hX : ∀ n,Measurable (X n))
    (E : ∀ n,Set (Ω n)) (hE : ∀ n,MeasurableSet (E n))
    (w : ∀ n,Ω n→ℝ) (hw : ∀ n,Measurable (w n)) (hw₀ : ∀ n x,0≤w n x)
    {B : ℝ} (hB : 0≤B)
    (hSq : ∀ᶠ n in atTop,Integrable (fun x ↦ (w n x)^2) (ν n) ∧
      (∫ x,(w n x)^2 ∂ν n)≤B) :
    let Y n (x : Ω n) := crossoverCompactBridgeInterpolatedPath (l n)
      (crossoverCompactDecodedChartIncrements (X n x))
    let D n (x : Ω n) := crossoverSourceCompactFlatPhase (a n) (X n x)-
      crossoverSourceCompactWindingSignTest k k (Y n x)
    (∀ ε>0,Tendsto (fun n ↦ (ν n).real {x | x∈E n ∧ ε<‖D n x‖}) atTop (𝓝 0)) →
    Tendsto (fun n ↦ ∫ x in E n,w n x*‖D n x‖ ∂ν n) atTop (𝓝 0) := by
  intro Y D hProb
  let F n := (E n).indicator (D n)
  have hY (n : ℕ) : Measurable (Y n) :=
    (measurable_crossoverCompactBridgeInterpolatedPath _).comp
      (measurable_crossoverCompactDecodedChartIncrements.comp (hX n))
  have hF (n : ℕ) : Measurable (F n) :=
    (((measurable_crossoverSourceCompactFlatPhase _).comp (hX n)).sub
      ((crossoverSourceCompactWindingSignTest k k).continuous.measurable.comp (hY n))).indicator (hE n)
  have hFourth : ∀ᶠ n in atTop,Integrable (fun x ↦ ‖F n x‖^4) (ν n) ∧
      (∫ x,‖F n x‖^4 ∂ν n)≤16 := by
    filter_upwards [hG] with n hn
    have hBound (x : Ω n) : ‖F n x‖≤2 := by
      change ‖(E n).indicator (D n) x‖≤2
      by_cases hx : x∈E n
      · rw [Set.indicator_of_mem hx]
        have hTest := ((crossoverSourceCompactWindingSignTest k k).norm_coe_le_norm (Y n x)).trans
          (norm_crossoverSourceCompactWindingSignTest_le k k)
        refine (norm_sub_le _ _).trans ?_
        simpa only [one_add_one_eq_two] using add_le_add
          (norm_crossoverSourceCompactFlatPhase _ (X n x) hn).le hTest
      · simp [hx]
    have hBound' (x : Ω n) : ‖F n x‖^4≤(16:ℝ) := by
      calc
        _ ≤ 2^4 := pow_le_pow_left₀ (norm_nonneg _) (hBound x) 4
        _ = _ := by norm_num
    have hI : Integrable (fun x ↦ ‖F n x‖^4) (ν n) :=
      (integrable_const (16:ℝ)).mono' (((hF n).norm.pow_const 4).aestronglyMeasurable)
        (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
          exact hBound' x)
    refine ⟨hI,?_⟩
    calc
      _ ≤ ∫ _x : Ω n,(16:ℝ) ∂ν n := integral_mono hI (integrable_const _) hBound'
      _ = _ := by simp only [integral_const,probReal_univ,one_smul]
  have hP (ε : ℝ) (hε : 0<ε) :
      Tendsto (fun n ↦ (ν n).real {x | ε<‖F n x‖}) atTop (𝓝 0) := by
    refine (hProb ε hε).congr fun n ↦ congrArg ((ν n).real) ?_
    ext x
    by_cases hx : x∈E n <;> simp [F,hx,not_lt_of_ge hε.le]
  refine (tendsto_integral_crossoverSource_weighted_norm_zero_of_fourth ν w hw hw₀ F hF hB
    (by norm_num : (0:ℝ)≤16) hSq hFourth hP).congr fun n ↦ ?_
  rw [← integral_indicator (hE n)]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by by_cases hx : x∈E n <;> simp [F,hx]

set_option maxHeartbeats 12000000 in
theorem exists_crossoverSourceCompact_actualWindingSign_weighted_on_regularChart
    (k : ℕ) (hk : 0<k) {T S qMax RMax : ℝ}
    (hT : 0<T) (hqMax₀ : 0≤qMax) (hqMax : qMax<1) (hRMax : 0<RMax)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (t W q : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0)) (hW : ∀ n,0<W n)
    (hTime : Tendsto (fun n ↦ (l n+2:ℝ)*t n) atTop (𝓝 T))
    (hWidth : Tendsto (fun n ↦ W n*t n) atTop (𝓝 S))
    (hHeatScale : ∀ n,W n*(1-q n)/3=(2*t n)⁻¹)
    (hq : ∀ n,q n∈Icc (0:ℝ) qMax) :
    let L n := 1+l n
    let Ω n := Fin (L n+1)→G[k]
    let ν n := ginibreSpectralHeatBridge k (t n) (L n)
    ∃ (δ : ℝ) (ζ : G[k]→M[k]) (X : ∀ n,Ω n→V[k,L n]) (B : ProbabilityMeasure P[k]),
      0<δ ∧ Measurable ζ ∧ (∀ n,Measurable (X n)) ∧
      (∀ u,ginibreAngularStepEnergy u<δ → ζ u=ginibreHermitianLogNear u.val) ∧
      (∀ n u i,‖ginibreCyclicCoordinateMatrix (X n u) i‖≤RMax) ∧
      (∀ n (u : Ω n),
        let p := (finRotate (L n+1)).symm
        let a := ginibreAngularIncrementWeight (q n)
        ginibreCyclicCoordinateTransfer p a (1-a) (X n u)=ginibreCyclicCoordinateEncode (ζ ∘ u)) ∧
      (∀ᵐ p ∂(B:Measure P[k]),p∈crossoverSourceCompactBasedLoopSet k) ∧
      let Y n (u : Ω n) := crossoverCompactBridgeInterpolatedPath (L n)
        (crossoverCompactDecodedChartIncrements (X n u))
      let μ (n : ℕ) : ProbabilityMeasure (Ω n) :=
        ⟨ν n,isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) (L n)⟩
      Tendsto (fun n ↦ (μ n).map (Y n)) atTop (𝓝 B) ∧
      ∀ δ' : ℝ,0<δ' → δ'≤δ →
      let A n : Set (Ω n) := {u | ∀ i,ginibreAngularStepEnergy (u i)<δ'}
      let Z n (u : Ω n) :=
        crossoverCompactChartLogAmplitude (t n) (W n) (q n) (X n u) (ζ ∘ u) u
      let w n := (A n).indicator (Real.exp ∘ Z n)
      (∃ K≥0,∀ᶠ n in atTop,Integrable (fun u ↦ (w n u)^2) (ν n) ∧
        (∫ u,(w n u)^2 ∂ν n)≤K) ∧
      ∀ a : ℕ→ℂ, (∀ᶠ n in atTop,‖a n‖<1) →
      Tendsto (fun n ↦ ∫ u in A n,Real.exp (Z n u)*
        ‖crossoverSourceCompactFlatPhase (a n) (X n u)-
          crossoverSourceCompactWindingSignTest k k (Y n u)‖ ∂ν n) atTop (𝓝 0) := by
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
  obtain ⟨δ₀,ζ,X,B,hδ₀,hζ,hX,hHerm,hNear,hRad,hTr,⟨m,C,hm₀,hm,hC,hMem⟩,
    hSupport,hWeak,hWinding⟩ := exists_crossoverSourceCompact_actualWindingSign_on_regularChart
      k hk hT hqMax₀ hqMax hRMax l hl t q ht ht₀ hTime hq
  obtain ⟨δ,K,hδ,hδLe,hK,hBound⟩ := exists_eventually_integral_sq_crossoverCompactChartLikelihood_le
    k hk hT hqMax₀ hqMax hm₀ hm hC hδ₀ L t W q ht ht₀ hW hTime' hL hWidth hHeatScale hq
    ζ hζ hHerm hNear X hX hTr hMem
  let Y n (u : Ω n) := crossoverCompactBridgeInterpolatedPath (L n)
    (crossoverCompactDecodedChartIncrements (X n u))
  refine ⟨δ,ζ,X,B,hδ,hζ,hX,(fun u hu ↦ (hNear u (hu.trans_le hδLe)).1),hRad,hTr,
    hSupport,hWeak,?_⟩
  intro δ' hδ' hδ'Le A Z w
  obtain ⟨hA,hSq⟩ := hBound δ' hδ' hδ'Le
  refine ⟨⟨K,hK.le,hSq⟩,?_⟩
  intro a ha
  have hG : ∀ᶠ n in atTop,IsUnit (ginibreFlatAugmentedSiteEdge (L n+1) (a n)).det := by
    filter_upwards [ha] with n hn
    have hGap : 0<1-‖a n‖^2 := by
      nlinarith only [mul_pos (sub_pos.mpr hn) (show 0<1+‖a n‖ by positivity)]
    exact (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le
      (L n) (a n) hGap le_rfl).1
  have hZ (n : ℕ) : Measurable (Z n) :=
    measurable_crossoverCompactChartLogAmplitude_comp (t n) (W n) (q n)
      (X n) (fun u ↦ ζ ∘ u) id (hX n)
      (measurable_pi_iff.mpr fun i ↦ hζ.comp (measurable_pi_apply i)) measurable_id (hTr n)
  have hw (n : ℕ) : Measurable (w n) := (hZ n).exp.indicator (hA n)
  have hw₀ (n : ℕ) (u : Ω n) : 0≤w n u := by
    by_cases hu : u∈A n <;> simp [w,hu,Real.exp_nonneg]
  let D n (u : Ω n) := crossoverSourceCompactFlatPhase (a n) (X n u)-
    crossoverSourceCompactWindingSignTest k k (Y n u)
  have hProb (ε : ℝ) (hε : 0<ε) :
      Tendsto (fun n ↦ (ν n).real {u | u∈A n ∧ ε<‖D n u‖}) atTop (𝓝 0) := by
    refine (hWinding δ' hδ' (hδ'Le.trans hδLe) a ha ε hε).congr fun n ↦ ?_
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [ae_ginibreSpectralHeatBridge_product_one k (t n) (L n)] with u hu
    change ginibreOrderedFinProduct u=1 at hu
    apply propext
    change ((u∈A n ∧ ginibreOrderedFinProduct u=1) ∧ ε<‖D n u‖) ↔
      u∈A n ∧ ε<‖D n u‖
    simp [hu]
  refine (tendsto_integral_crossoverSourceCompact_weightedFlatPhase_sub_signTest a hG
    ν X hX A hA w hw hw₀ hK.le hSq hProb).congr fun n ↦ ?_
  apply setIntegral_congr_fun (hA n)
  intro u hu
  change u∈A n at hu
  change (A n).indicator (Real.exp ∘ Z n) u*‖D n u‖=Real.exp (Z n u)*‖D n u‖
  rw [Set.indicator_of_mem hu]
  rfl

end NHBandPoisson
