module

public import NHBandPoisson.CrossoverCenterPhysicalHeatFrameDeterminant
public import NHBandPoisson.CrossoverWeightedProbabilityTransfer

/-! An everywhere-defined removal of the angular linear phase
provides measurable determinant tail events for likelihood transport. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Kronecker

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "I[" l "," k "]" => (J[l]×(F[k]×F[k]))
local notation "X[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "V[" k "," l "]" => (J[l]×(F[k]×F[k])→ℝ)

theorem measurable_crossoverPhysicalMatrixInv
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    {A : Ω→Matrix I I ℂ} (hA : Measurable A) : Measurable (fun z ↦ (A z)⁻¹) := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv]
  exact (continuous_id.matrix_det.measurable.comp hA).inv.smul
    (continuous_id.matrix_adjugate.measurable.comp hA)

private theorem centerPhysical_measurable_matrix_mul
    {Ω I J K : Type*} [MeasurableSpace Ω] [Fintype J]
    {A : Ω→Matrix I J ℂ} {B : Ω→Matrix J K ℂ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun z ↦ A z*B z) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun k ↦ ?_
  exact Finset.measurable_sum _ fun j _ ↦
    (hA.eval_matrix (i:=i) (j:=j)).mul (hB.eval_matrix (i:=j) (j:=k))

set_option maxHeartbeats 4200000 in
theorem measurable_crossoverPhysicalLocalCovariance
    {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {g h : Ω→M[k]}
    (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun z ↦ ginibreLocalSpecialEdgeCovariance (g z) (h z)) := by
  let G (z : Ω) := h z*(h z)ᴴ
  let Z (z : Ω) := Matrix.fromCols (-g z) (G z)
  let W (z : Ω) := ginibreLocalSpecialWeight (g z) (h z)
  have hG : Measurable G := ginibreMeasurable_matrix_mul hh (continuous_id.matrix_conjTranspose.measurable.comp hh)
  have hZ : Measurable Z := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval ?_
    rintro (j|j)
    · exact (hg.eval_matrix (i:=i) (j:=j)).neg
    · exact hG.eval_matrix (i:=i) (j:=j)
  have hg₂ : Measurable (fun z ↦ g z*(g z)ᴴ) :=
    centerPhysical_measurable_matrix_mul hg (continuous_id.matrix_conjTranspose.measurable.comp hg)
  have hW : Measurable W := by
    change Measurable (fun z ↦ (1/3:ℂ) • (g z*(g z)ᴴ+1+G z))
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    change Measurable (fun z ↦ (1/3:ℂ)*((g z*(g z)ᴴ) i j+(1:M[k]) i j+G z i j))
    exact (((hg₂.eval_matrix (i:=i) (j:=j)).add_const _).add
      (hG.eval_matrix (i:=i) (j:=j))).const_mul _
  have hC : Measurable (fun z ↦ Matrix.fromBlocks (1:M[k]) 0 0 (G z)) :=
    (continuous_const.matrix_fromBlocks continuous_const continuous_const continuous_id).measurable.comp hG
  let L (z : Ω) := (Z z)ᴴ*(W z)⁻¹
  have hL : Measurable L := centerPhysical_measurable_matrix_mul
    (continuous_id.matrix_conjTranspose.measurable.comp hZ) (measurable_crossoverPhysicalMatrixInv hW)
  have hQ : Measurable (fun z ↦ L z*Z z) := centerPhysical_measurable_matrix_mul hL hZ
  change Measurable (fun z ↦ (1/3:ℂ) • Matrix.fromBlocks (1:M[k]) 0 0 (G z)-
    (1/9:ℂ) • ((Z z)ᴴ*(W z)⁻¹*Z z))
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  change Measurable (fun z ↦ (1/3:ℂ)*(Matrix.fromBlocks (1:M[k]) 0 0 (G z)) i j-
    (1/9:ℂ)*(L z*Z z) i j)
  exact ((hC.eval_matrix (i:=i) (j:=j)).const_mul _).sub
    ((hQ.eval_matrix (i:=i) (j:=j)).const_mul _)

open scoped Matrix.Norms.Operator in
private theorem centerPhysical_continuous_angular {k : ℕ} :
    Continuous (fun Y : M[k] ↦ ginibreMatrixExponential ((-Complex.I) • Y)) :=
  NormedSpace.exp_continuous.comp (continuous_const_smul _)

set_option maxHeartbeats 8500000 in
theorem measurable_crossoverCenterPhysicalEdgeRatio (k l : ℕ) :
    Measurable (fun z : (J[l]→X[k])×(J[l]→M[k]) ↦ crossoverCenterPhysicalEdgeRatio z.1 z.2) := by
  let Ω := (J[l]→X[k])×(J[l]→M[k])
  let g (z : Ω) := crossoverCenterPhysicalBackward z.1
  let h (z : Ω) := crossoverCenterPhysicalForward z.1
  let e (z : Ω) := crossoverCenterPhysicalAngular z.2
  let B (z : Ω) (i : J[l]) := ginibreLocalSpecialEdgeCovariance (g z i) (h z i)
  have hT (i : J[l]) : Measurable (fun z : Ω ↦ ginibreFrameTriangular (z.1 i)) :=
    continuous_ginibreFrameTriangular_allRanks.measurable.comp ((measurable_pi_apply i).comp measurable_fst)
  have hg (i : J[l]) : Measurable (fun z ↦ g z i) :=
    measurable_crossoverPhysicalMatrixInv (hT ((finRotate (l+1)).symm i))
  have hh (i : J[l]) : Measurable (fun z ↦ h z i) := hT i
  have he (i : J[l]) : Measurable (fun z ↦ e z i) := by
    exact centerPhysical_continuous_angular.measurable.comp ((measurable_pi_apply i).comp measurable_snd)
  have hB (i : J[l]) : Measurable (fun z ↦ B z i) := measurable_crossoverPhysicalLocalCovariance (hg i) (hh i)
  let D (z : Ω) := crossoverLocalGaugedAugmented (g z) (h z) (fun _ ↦ 1) (e z) 0
  have hD : Measurable D := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    cases i with
    | inl i =>
      cases j with
      | inl j => exact measurable_const
      | inr j => simp only [D,crossoverLocalGaugedAugmented,zero_mul]; exact measurable_const
    | inr i =>
      cases j with
      | inl j => simp only [D,crossoverLocalGaugedAugmented,star_zero,neg_zero,zero_mul]; exact measurable_const
      | inr j =>
        change Measurable (fun z : Ω ↦
          (if i.1=j.1 then B z (finRotate (l+1) i.1) (.inl i.2.1) (.inl j.2.1)*e z i.1 i.2.2 j.2.2+
            B z i.1 (.inr i.2.1) (.inr j.2.1)*(1:M[k]) i.2.2 j.2.2 else 0)+
          (if j.1=finRotate (l+1) i.1 then B z j.1 (.inl i.2.1) (.inr j.2.1)*e z i.1 i.2.2 j.2.2 else 0)+
          (if j.1=(finRotate (l+1)).symm i.1 then B z i.1 (.inr i.2.1) (.inl j.2.1)*(1:M[k]) i.2.2 j.2.2 else 0))
        split_ifs <;> fun_prop (disch := assumption)
  exact (continuous_id.matrix_det.measurable.comp hD).div_const _

theorem measurable_crossoverCenterPhysicalAngularLog {k l : ℕ} :
    Measurable (fun p : ComplexUnitary F[k]×V[k,l] ↦ crossoverCenterPhysicalAngularLog p.1 p.2) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  let u (p : ComplexUnitary F[k]×V[k,l]) :=
    ginibreClosedHeightReadout p.1 (crossoverCompactDecodedChartIncrements p.2) i
  have hu : Measurable u := (measurable_pi_apply i).comp
    ((measurable_ginibreClosedHeightReadout l).comp
      (measurable_fst.prodMk (measurable_crossoverCompactDecodedChartIncrements.comp measurable_snd)))
  have hv : Measurable (fun p ↦ (u p).val) := measurable_subtype_coe.comp hu
  have hY : Measurable (fun p : ComplexUnitary F[k]×V[k,l] ↦ ginibreCyclicCoordinateMatrix p.2 i) :=
    (measurable_pi_apply i).comp (measurable_crossoverCenterAngularChartMatrix measurable_snd)
  exact ginibreMeasurable_matrix_mul (ginibreMeasurable_matrix_mul hv hY)
    (continuous_id.matrix_conjTranspose.measurable.comp hv)

theorem measurable_crossoverCenterPhysicalEdgeRatioPhaseRemoved (k l : ℕ) :
    Measurable (fun z : (J[l]→X[k])×(J[l]→M[k]) ↦ crossoverCenterPhysicalEdgeRatioPhaseRemoved z.1 z.2) := by
  have hTr (i : J[l]) : Measurable (fun z : (J[l]→X[k])×(J[l]→M[k]) ↦ (z.2 i).trace) :=
    continuous_id.matrix_trace.measurable.comp ((measurable_pi_apply i).comp measurable_snd)
  exact (measurable_crossoverCenterPhysicalEdgeRatio k l).div
    (Complex.continuous_exp.measurable.comp ((Finset.measurable_sum _ fun i _ ↦ hTr i).const_mul _))

theorem norm_crossoverCenterPhysicalEdgeRatioPhaseRemoved_sub_on_closed {k l : ℕ}
    (x : J[l]→X[k]) (Z : V[k,l])
    (hZ : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements Z)=1) (c : ℂ) :
    let Y := ginibreCyclicCoordinateMatrix Z
    let q := ((k+1:ℕ):ℤ)*crossoverSourceCircleLoopWinding (crossoverSourceCompactDecodedTraceLoop Z hZ)
    ‖crossoverCenterPhysicalEdgeRatioPhaseRemoved x Y-c‖ =
      ‖crossoverCenterPhysicalEdgeRatio x Y-(-1:ℂ)^q*c‖ := by
  intro Y q
  have hPhase := exp_trace_ginibreCenterInverse_mul_angularLinear_eq_windingSign Z hZ
  dsimp only at hPhase
  rw [trace_ginibreCenterInverse_mul_angularLinear] at hPhase
  change Complex.exp ((((k+1:ℕ):ℂ)/2)*(-Complex.I)*(∑ i,(Y i).trace))=(-1:ℂ)^q at hPhase
  have hNorm : ‖(-1:ℂ)^q‖=1 := by rw [norm_zpow,norm_neg,norm_one,_root_.one_zpow]
  have hNe : (-1:ℂ)^q≠0 := zpow_ne_zero _ (by norm_num)
  unfold crossoverCenterPhysicalEdgeRatioPhaseRemoved
  rw [hPhase]
  have hEq : crossoverCenterPhysicalEdgeRatio x Y/(-1:ℂ)^q-c =
      (crossoverCenterPhysicalEdgeRatio x Y-(-1:ℂ)^q*c)/(-1:ℂ)^q := by
    field_simp [hNe]
  rw [hEq,norm_div,hNorm,div_one]

end NHBandPoisson
