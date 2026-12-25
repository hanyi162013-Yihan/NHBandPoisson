module

public import NHBandPoisson.CrossoverBoundedTubeDeterminantMean
public import NHBandPoisson.CrossoverSourceCompactWindingWeighted

/-! The physical determinant can be replaced by its limiting
coefficient times the exact compact phase in mean on bounded tubes. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "X[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "V[" k "," l "]" => (J[l]×(F[k]×F[k])→ℝ)

theorem crossoverCenterPhysicalEdgeRatio_eq_flatPhase_mul {k l : ℕ}
    (x : J[l]→X[k]) (Z : V[k,l]) :
    let Y := ginibreCyclicCoordinateMatrix Z
    crossoverCenterPhysicalEdgeRatio x Y =
      crossoverSourceCompactFlatPhase 0 Z*crossoverCenterPhysicalEdgeRatioPhaseRemoved x Y := by
  intro Y
  let G := ginibreFlatAugmentedSiteEdge (l+1) 0
  have hG : IsUnit G.det := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l 0
    (by norm_num : (0:ℝ)<1) (by simp)).1
  have hTr (i : J[l]) : ((Y i).trace.re:ℂ)=(Y i).trace := by
    apply Complex.ext
    · rw [Complex.ofReal_re]
    · rw [Complex.ofReal_im,ginibreHermitian_trace_im_eq_zero _ (isHermitian_ginibreCyclicCoordinateMatrix Z i)]
  unfold crossoverSourceCompactFlatPhase crossoverCenterPhysicalEdgeRatioPhaseRemoved
  rw [ginibreFlatAngularTraceCoefficient_eq_half (k+1) 0 hG]
  change _=Complex.exp ((((k+1:ℕ):ℂ)/2)*(-Complex.I)*(∑ i,((Y i).trace.re:ℂ)))*_
  simp only [hTr]
  field_simp [Complex.exp_ne_zero]

set_option maxHeartbeats 8500000 in
theorem exists_tendsto_lintegral_crossoverCenterPhysicalEdgeRatio_flatPhase_on_tube
    (k : ℕ) :
    ∃ δ>0, ∀ {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (μ : ∀ n,Measure (Ω n))
      (l : ℕ→ℕ) (_hl : Tendsto l atTop atTop)
      (X : ∀ n,Ω n→Fin (l n)→X[k]) (Z : ∀ n,Ω n→V[k,l n])
      (_hX : ∀ n,Measurable (X n)) (_hZ : ∀ n,Measurable (Z n))
      {B : ℝ≥0∞} (_hB : B≠⊤) (_hMass : ∀ᶠ n in atTop,μ n univ≤B)
      (c : ℂ),
      let x n (ω : Ω n) := ginibreFrameCloseCoordinates (X n ω)
      let Y n (ω : Ω n) := ginibreCyclicCoordinateMatrix (Z n ω)
      let r n (ω : Ω n) := crossoverCenterJointChartSize (Y n ω) (X n ω,0)
      (∀ e>0,Tendsto (fun n ↦ μ n {ω | e<‖crossoverCenterPhysicalEdgeRatioPhaseRemoved
        (x n ω) (Y n ω)-c‖}) atTop (𝓝 0)) →
      ∀ (E : ∀ n,Set (Ω n)) (_hE : ∀ n,MeasurableSet (E n)) (K : ℝ),
      (∀ᶠ n in atTop,∀ ω∈E n, (∀ i,r n ω i≤δ) ∧ (∑ i,(r n ω i)^2)≤K) →
      Tendsto (fun n ↦ ∫⁻ ω in E n,ENNReal.ofReal
        ‖crossoverCenterPhysicalEdgeRatio (x n ω) (Y n ω)-crossoverSourceCompactFlatPhase 0 (Z n ω)*c‖ ∂μ n)
        atTop (𝓝 0) := by
  obtain ⟨C,δ,hC,hδ,H⟩ := exists_norm_crossoverCenterPhysicalEdgeRatioPhaseRemoved_le_energy k
  refine ⟨δ,hδ,?_⟩
  intro Ω _ μ l hl X Z hX hZ B hB hMass c x Y r hTail E hE K hTube
  let F n (ω : Ω n) := (x n ω,Y n ω)
  let D n := (fun p ↦ crossoverCenterPhysicalEdgeRatioPhaseRemoved p.1 p.2) ∘ F n
  have hD (n : ℕ) : Measurable (D n) := by
    have hF : Measurable (F n) := (measurable_ginibreFrameCloseCoordinates.comp (hX n)).prodMk
      (measurable_crossoverCenterAngularChartMatrix (hZ n))
    exact (measurable_crossoverCenterPhysicalEdgeRatioPhaseRemoved k (l n)).comp hF
  have hBound : ∀ᶠ n in atTop,∀ ω∈E n,‖D n ω‖≤Real.exp (C*K) := by
    filter_upwards [hl.eventually_ge_atTop 2,hTube] with n hn ht ω hω
    obtain ⟨hClip,hEnergy⟩ := ht ω hω
    have hLocal (i : J[l n]) := crossoverCenterJointChartSize_bounds (Y n ω) (X n ω,0) i
    have hClosed : ginibreOrderedFinProduct (ginibreFrameTriangularUnit ∘ x n ω)=1 :=
      ginibreFrameCloseCoordinates_product_eq_one (X n ω)
    have hE := H (l n) (by omega) (x n ω) (Y n ω) hClosed (r n ω)
      (fun i ↦ ⟨(hLocal i).1,hClip i⟩) (fun i ↦ (hLocal i).2.1) (fun i ↦ (hLocal i).2.2.1)
      (fun i ↦ (hLocal i).2.2.2.1) (fun i ↦ (hLocal i).2.2.2.2)
    exact hE.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hEnergy hC))
  have hMass' : ∀ᶠ n in atTop,μ n univ≤ENNReal.ofReal B.toReal := by
    simpa only [ENNReal.ofReal_toReal hB] using hMass
  refine (tendsto_lintegral_crossoverBoundedTubeNormError_zero μ D hD E hE c ENNReal.toReal_nonneg
    (Real.exp_nonneg _) hMass' hBound hTail).congr fun n ↦ ?_
  apply setLIntegral_congr_fun (hE n)
  intro ω _
  have hG : IsUnit (ginibreFlatAugmentedSiteEdge (l n+1) 0).det :=
    (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le (l n) 0 (by norm_num : (0:ℝ)<1) (by simp)).1
  have hPhase : ‖crossoverSourceCompactFlatPhase 0 (Z n ω)‖=1 := norm_crossoverSourceCompactFlatPhase 0 (Z n ω) hG
  change ENNReal.ofReal ‖crossoverCenterPhysicalEdgeRatioPhaseRemoved (x n ω) (Y n ω)-c‖=
    ENNReal.ofReal ‖crossoverCenterPhysicalEdgeRatio (x n ω) (ginibreCyclicCoordinateMatrix (Z n ω))-
      crossoverSourceCompactFlatPhase 0 (Z n ω)*c‖
  rw [crossoverCenterPhysicalEdgeRatio_eq_flatPhase_mul (x n ω) (Z n ω),← mul_sub,norm_mul,hPhase,one_mul]

end NHBandPoisson
