module

public import NHBandPoisson.CrossoverBulkHaarSchurMeasurable
public import NHBandPoisson.CrossoverBulkRetainedHaarTests
public import NHBandPoisson.CrossoverSourcePositiveShiftedEnvelope
public import NHBandPoisson.GinibrePhysicalGradeZeroMeasurable
public import NHBandPoisson.CrossoverIntegratedProductError
public import NHBandPoisson.CrossoverBulkScalarPhaseReadout

/-! The exact retained Schur test is measurable jointly in the strict
Schur source and the Haar, radial, angular and positive coordinates. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator BoundedContinuousFunction

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "G" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "V" => J×(F×F)→ℝ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "Y" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "E[" Ω "]" => (J→M)×(Ω×(Fin l→X))

set_option maxHeartbeats 1800000 in
theorem measurable_crossoverSourcePositiveShiftedExponent_joint (W : ℝ) (a : ℂ) :
    Measurable (fun p : Y×M ↦ crossoverSourcePositiveShiftedExponent W a p.2 p.1) := by
  let σ : ℂ := ((Real.sqrt (W*(l+1:ℝ)))⁻¹:ℝ)
  let T (p : Y×M) : M := a • (1:M)+σ • p.2
  have hT : Measurable T := measurable_const.add ((measurable_snd : Measurable
    (Prod.snd : Y×M→M)).const_smul σ)
  let C (p : Y×M) : ℝ := ginibreRingPhysicalSchurCost p.1 p.2
  have hC : Measurable C := measurable_ginibreRingPhysicalSchurCost (k:=k) (l:=l)
  let v (p : Y×M) : Y×M := (p.1,T p)
  let v₀ (p : Y×M) : Y×M := (p.1,1)
  have hv : Measurable v := measurable_fst.prodMk hT
  have hv₀ : Measurable v₀ := measurable_fst.prodMk measurable_const
  have h₁ : Measurable (C ∘ v) := hC.comp hv
  have h₂ : Measurable (C ∘ v₀) := hC.comp hv₀
  change Measurable (fun p : Y×M ↦ -W*((C ∘ v) p-‖a‖^2*(C ∘ v₀) p))
  exact (h₁.sub (h₂.const_mul (‖a‖^2))).const_mul (-W)

def crossoverBulkRawSchurMark {Ω : Type*}
    (Z : Ω→V) (b W : ℝ) (a : ℂ) (d : F→ℂ) (A : M) (f : ℂ→ℂ) (p : G×E[Ω]) : ℂ :=
  let x := (ginibreFrameQuadraticReadoutEquiv (k+1) l).symm p.2.2.2
  let γ := crossoverCompactDecodedChartIncrements (Z p.2.2.1)
  let σ := (Real.sqrt ((l+1:ℝ)*W))⁻¹
  let z (i : F) := a+(σ:ℂ)*d i
  let y := ginibreClosedHeightReadout p.1 γ
  let U := Complex.exp (crossoverSchurShiftedRadialExponent a d W
    (fun i : J ↦ p.1*ginibreGroupIntervalProduct γ 0 i.val))
  let P : ℂ := Real.exp (crossoverSourcePositiveShiftedExponent W a A x)
  let C := compactPhaseCharacter 1 (ginibreCyclicOrdinaryAngularAction (finRotate (l+1)).symm W (‖a‖^2)
    (ginibreCyclicCoordinateMatrix (Z p.2.2.1))).im
  let radialDet := crossoverBulkPhysicalShiftedRadialDeterminant (fun _ : Ω ↦ p.1) Z a
  let Q := radialDet z p.2/radialDet (fun _ ↦ a) p.2
  let φ := Complex.exp (crossoverBulkScalarAngularPhase p.1 (Z p.2.2.1))
  let B := crossoverBulkPhysicalBorderDeterminant a z x y p.2.1 W (Matrix.diagonal d) A
  ((C*(Q*(U*P))*φ)*f B)*(crossoverBulkRetainedNormalizedChart (fun _ : Ω ↦ p.1) Z b).indicator
    (fun z ↦ crossoverBulkNormalizedScalarFactor a (ginibreFrameCloseCoordinates z.2.2) p.1 (Z z.2.1) z.1) p.2

set_option maxHeartbeats 8900000 in
theorem measurable_crossoverBulkRawSchurMark_joint
    {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    (Z : Ω→V) (hZ : Measurable Z) (b W : ℝ) (a : ℂ) (ha : ‖a‖^2<1) (d : F→ℂ)
    (A : U→M) (hA : Measurable A)
    (f : ℂ→ℂ) (hf : Measurable f)
    (hCut : MeasurableSet (crossoverBulkRetainedNormalizedChart (fun _ : Ω ↦ (1:G)) Z b)) :
    Measurable (fun p : U×(G×E[Ω]) ↦ crossoverBulkRawSchurMark Z b W a d (A p.1) f p.2) := by
  let x := (ginibreFrameQuadraticReadoutEquiv (k+1) l).symm
  let γ (u : Ω) := crossoverCompactDecodedChartIncrements (Z u)
  let σ := (Real.sqrt ((l+1:ℝ)*W))⁻¹
  let z (i : F) := a+(σ:ℂ)*d i
  let G₀ := U×(G×E[Ω])
  let anchor (p : G₀) := p.2.1
  let ω (p : G₀) := p.2.2.2.1
  let pos (p : G₀) := x p.2.2.2.2
  let rad (p : G₀) := p.2.2.1
  let endp (p : G₀) := ginibreClosedHeightReadout (anchor p) (γ (ω p))
  have hAnchor : Measurable anchor := measurable_fst.comp measurable_snd
  have hω : Measurable ω := measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hpos : Measurable pos := x.measurable.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hrad : Measurable rad := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hγ : Measurable γ := measurable_crossoverCompactDecodedChartIncrements.comp hZ
  have hendp : Measurable endp := (measurable_ginibreClosedHeightReadout l).comp (hAnchor.prodMk (hγ.comp hω))
  have hS := (measurable_crossoverBulkRetainedScalar_joint_anchor a Z hZ b hCut).comp
    (measurable_snd : Measurable (Prod.snd : G₀→G×E[Ω]))
  have hU := Complex.continuous_exp.measurable.comp
    ((measurable_crossoverSchurShiftedRadialExponent_joint_anchor γ hγ a d W).comp (hAnchor.prodMk hω))
  have hP := Complex.continuous_ofReal.measurable.comp
    (((measurable_crossoverSourcePositiveShiftedExponent_joint (k:=k) (l:=l) W a).comp
      (hpos.prodMk (hA.comp measurable_fst))).exp)
  have hC := (measurable_compactPhaseCharacter 1).comp (Complex.measurable_im.comp
    ((measurable_ginibreCyclicOrdinaryAngularAction (finRotate (l+1)).symm W (‖a‖^2)).comp
      (measurable_crossoverCenterAngularChartMatrix (hZ.comp hω))))
  have hQ := ((measurable_crossoverBulkPhysicalShiftedRadialDeterminant_joint_anchor Z hZ a z).div
    (measurable_crossoverBulkPhysicalShiftedRadialDeterminant_joint_anchor Z hZ a (fun _ ↦ a))).comp
    (measurable_snd : Measurable (Prod.snd : G₀→G×E[Ω]))
  have hφ := Complex.continuous_exp.measurable.comp
    (measurable_crossoverBulkScalarAngularPhase_comp (k:=k) (l:=l) hAnchor (hZ.comp hω))
  have hB : Measurable (fun p : G₀ ↦
      f (crossoverBulkPhysicalBorderDeterminant a z (pos p) (endp p) (rad p) W (Matrix.diagonal d) (A p.1))) :=
    hf.comp (measurable_crossoverBulkPhysicalBorderDeterminant_joint hpos hendp hrad W a ha z
      (show Measurable (fun _ : G₀ ↦ Matrix.diagonal d) from measurable_const) (hA.comp measurable_fst))
  exact (((hC.mul (hQ.mul (hU.mul hP))).mul hφ).mul hB).mul hS

set_option maxHeartbeats 6200000 in
theorem integrable_and_integral_norm_crossoverBulkRawSchurMark_le
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure (J→M)) (ν : Measure Ω) (κ : Measure (Fin l→X))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure κ]
    (Z : Ω→V) (hZ : Measurable Z) (b W : ℝ) (a : ℂ) (ha : ‖a‖^2<1) (d : F→ℂ)
    (A : M) (f : ℂ→ᵇℂ) (C : Set Ω) (hC : MeasurableSet C) :
    let H := complexUnitaryHaar F
    let N := μ.prod (ν.prod κ)
    let Cut (u : G) := crossoverBulkRetainedNormalizedChart (fun _ : Ω ↦ u) Z b
    let S (u : G) (p : E[Ω]) := (Cut u).indicator
      (fun z ↦ crossoverBulkNormalizedScalarFactor a (ginibreFrameCloseCoordinates z.2.2) u (Z z.2.1) z.1) p
    let z (i : F) := a+(((Real.sqrt ((l+1:ℝ)*W))⁻¹:ℝ):ℂ)*d i
    let GR (u : G) := crossoverBulkPhysicalShiftedRadialDeterminant (fun _ : Ω ↦ u) Z a
    let Q (u : G) (p : E[Ω]) := GR u z p/GR u (fun _ ↦ a) p
    let x := (ginibreFrameQuadraticReadoutEquiv (k+1) l).symm
    let U (u : G) (p : Ω) := C.indicator (fun y ↦ Complex.exp (crossoverSchurShiftedRadialExponent a d W
      (fun i : J ↦ u*ginibreGroupIntervalProduct (crossoverCompactDecodedChartIncrements (Z y)) 0 i.val))) p
    let V₀ (p : Fin l→X) : ℂ := Real.exp (crossoverSourcePositiveShiftedExponent W a A (x p))
    (hCut : MeasurableSet (Cut 1)) →
    (∀ u p,p∈Cut u → ‖Q u p‖≤2) →
    (∀ᵐ p : G×E[Ω] ∂H.prod N,p.2∈Cut p.1 → p.2.2.1∈C) →
    ∀ {R K U₀ P₀ : ℝ},0≤R → 0≤U₀ →
    μ.real univ≤R →
    (∀ u,Integrable (fun p ↦ ‖S u p‖^2) N ∧ (∫ p,‖S u p‖^2 ∂N)≤K) →
    (∀ u,Integrable (fun p ↦ ‖U u p‖^2) ν ∧ (∫ p,‖U u p‖^2 ∂ν)≤U₀) →
    (Integrable (fun p ↦ ‖V₀ p‖^2) κ ∧ (∫ p,‖V₀ p‖^2 ∂κ)≤P₀) →
    Integrable (crossoverBulkRawSchurMark Z b W a d A f) (H.prod N) ∧
      (∫ p,‖crossoverBulkRawSchurMark Z b W a d A f p‖ ∂H.prod N)≤
        (2*Real.sqrt (R*(U₀*P₀))*Real.sqrt K)*‖f‖ := by
  intro H N Cut S z GR Q x U V₀ hCut hQ hCae R K U₀ P₀ hR hU₀ hRbound hSq hAng hPos
  let I := crossoverBulkRawSchurMark Z b W a d A f
  let C' : Set (G×E[Ω]) := {p | p.2.2.1∈C}
  let I₀ := C'.indicator I
  have hI : Measurable I := by
    let read (p : G×E[Ω]) : M×(G×E[Ω]) := (A,p)
    have hRead : Measurable read := measurable_const.prodMk measurable_id
    let mark (p : M×(G×E[Ω])) := crossoverBulkRawSchurMark Z b W a d p.1 f p.2
    have hMark : Measurable mark := measurable_crossoverBulkRawSchurMark_joint Z hZ b W a ha d
      id measurable_id f f.continuous.measurable hCut
    change Measurable (mark ∘ read)
    exact hMark.comp hRead
  have hRead : Measurable (fun p : G×E[Ω] ↦ p.2.2.1) := measurable_fst.comp
    (measurable_snd.comp measurable_snd)
  have hI₀ : Measurable I₀ := hI.indicator (hRead hC)
  have hS : Measurable (fun p : G×E[Ω] ↦ S p.1 p.2) :=
    measurable_crossoverBulkRetainedScalar_joint_anchor a Z hZ b hCut
  have hU u : Measurable (U u) := by
    let γ (p : Ω) := crossoverCompactDecodedChartIncrements (Z p)
    have hγ : Measurable γ := measurable_crossoverCompactDecodedChartIncrements.comp hZ
    exact (Complex.continuous_exp.measurable.comp
      ((measurable_crossoverSchurShiftedRadialExponent_joint_anchor γ hγ a d W).comp
        (measurable_const.prodMk measurable_id : Measurable (fun p : Ω ↦ (u,p))))).indicator hC
  have hV₀ : Measurable V₀ := Complex.continuous_ofReal.measurable.comp
    (((measurable_crossoverSourcePositiveShiftedExponent_joint (k:=k) (l:=l) W a).comp
      (x.measurable.prodMk (show Measurable (fun _ : Fin l→X ↦ A) from measurable_const))).exp)
  have hPt (u : G) (p : E[Ω]) :
      ‖I₀ (u,p)‖≤(2*‖f‖)*(‖U u p.2.1‖*‖V₀ p.2.2‖*‖S u p‖) := by
    by_cases hc : p.2.1∈C
    · rw [show I₀ (u,p)=I (u,p) from indicator_of_mem (show (u,p)∈C' from hc) I]
      by_cases hp : p∈Cut u
      · let v := compactPhaseCharacter 1 (ginibreCyclicOrdinaryAngularAction
          (finRotate (l+1)).symm W (‖a‖^2) (ginibreCyclicCoordinateMatrix (Z p.2.1))).im
        let φ := Complex.exp (crossoverBulkScalarAngularPhase u (Z p.2.1))
        let B := crossoverBulkPhysicalBorderDeterminant a z (x p.2.2)
          (ginibreClosedHeightReadout u (crossoverCompactDecodedChartIncrements (Z p.2.1))) p.1 W (Matrix.diagonal d) A
        have heq : I (u,p)=((v*(Q u p*(U u p.2.1*V₀ p.2.2))*φ)*f B)*S u p := by
          unfold I crossoverBulkRawSchurMark U
          rw [indicator_of_mem hc]
        rw [heq]
        simp only [norm_mul,show ‖v‖=1 from norm_compactPhaseCharacter _ _,
          show ‖φ‖=1 from norm_exp_crossoverBulkScalarAngularPhase _ _,one_mul,mul_one]
        calc
          _ ≤ (2*(‖U u p.2.1‖*‖V₀ p.2.2‖)*‖f‖)*‖S u p‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul
              (mul_le_mul_of_nonneg_right (hQ u p hp) (by positivity)) (f.norm_coe_le_norm B) (norm_nonneg _)
              (by positivity)) (norm_nonneg _)
          _ = _ := by ring
      · have hi : I (u,p)=0 := by
          unfold I crossoverBulkRawSchurMark
          simp only [Cut,indicator_of_notMem hp,mul_zero]
        rw [hi,norm_zero]
        positivity
    · rw [show I₀ (u,p)=0 from indicator_of_notMem (show (u,p)∉C' from hc) I,norm_zero]
      positivity
  have hSect (u : G) : Integrable (fun p ↦ I₀ (u,p)) N ∧
      (∫ p,‖I₀ (u,p)‖ ∂N)≤(2*Real.sqrt (R*(U₀*P₀))*Real.sqrt K)*‖f‖ := by
    let read (p : E[Ω]) : G×E[Ω] := (u,p)
    have hRead : Measurable read := measurable_const.prodMk measurable_id
    have hi : Measurable (I₀ ∘ read) := hI₀.comp hRead
    have hs : Measurable ((fun p : G×E[Ω] ↦ S p.1 p.2) ∘ read) := hS.comp hRead
    obtain ⟨hi,hb⟩ := integrable_and_integral_norm_le_of_product_square_bound μ ν κ
      (I₀ ∘ read) (S u) hi hs (fun p ↦ ‖U u p‖) (fun p ↦ ‖V₀ p‖)
      (hU u).norm hV₀.norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (hSq u).1 (hAng u).1 hPos.1
      (show 0≤2*‖f‖ by positivity) (hPt u)
    have hp : 0≤∫ p,‖V₀ p‖^2 ∂κ := integral_nonneg fun _ ↦ sq_nonneg _
    have hu : 0≤∫ p,‖U u p‖^2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
    have hProducts := mul_le_mul hRbound (mul_le_mul (hAng u).2 hPos.2 hp hU₀) (mul_nonneg hu hp) hR
    refine ⟨hi,hb.trans ?_⟩
    calc
      _ ≤ (2*‖f‖)*Real.sqrt (R*(U₀*P₀))*Real.sqrt K :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hProducts) (by positivity))
          (Real.sqrt_le_sqrt (hSq u).2) (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  obtain ⟨hI₀Int,hI₀Bound⟩ := integrable_prod_and_integral_norm_le_of_uniform_sections H N I₀ hI₀ hSect
  have hEq : I₀=ᵐ[H.prod N] I := by
    filter_upwards [hCae] with p hp
    by_cases h : p.2∈Cut p.1
    · exact indicator_of_mem (show p∈C' from hp h) I
    · have hi : I p=0 := by
        unfold I crossoverBulkRawSchurMark
        simp only [Cut,indicator_of_notMem h,mul_zero]
      by_cases hc : p.2.2.1∈C
      · exact indicator_of_mem (show p∈C' from hc) I
      · rw [show I₀ p=0 from indicator_of_notMem (show p∉C' from hc) I,hi]
  refine ⟨hI₀Int.congr hEq,?_⟩
  rw [← integral_congr_ae (hEq.mono fun _ h ↦ congrArg norm h)]
  exact hI₀Bound

end NHBandPoisson
