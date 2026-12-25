module

public import NHBandPoisson.CrossoverCenterPositiveLagCoupling
public import NHBandPoisson.CrossoverCenterHermitianPositiveGaussian
public import NHBandPoisson.CrossoverSourcePositiveGaussianCoordinates
public import NHBandPoisson.CrossoverGaussianOpenGridError

/-! The pinned Hermitian tangent limit holds on the Gaussian grid
used by the positive frame law. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology Matrix.Norms.L2Operator Kronecker

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "P[" k "]" => (Fin (k+1)×Fin (k+1))
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "Grid[" l "," k "]" => J[l]×P[k]→ℝ
local notation "μ[" l "," k "]" => Measure.pi (fun _ : J[l]×P[k] ↦ gaussianReal 0 1)

theorem continuous_crossoverCenterHermitianPositiveLagCoefficient {l k : ℕ} :
    Continuous (crossoverCenterHermitianPositiveLagCoefficient (l:=l) (k:=k)) := by
  unfold crossoverCenterHermitianPositiveLagCoefficient
  refine continuous_const.mul (continuous_finsetSum _ fun h _ ↦ continuous_const.mul ?_)
  refine continuous_finsetSum _ fun i _ ↦ ?_
  have hTr : Continuous (fun T : M[k] ↦ T.trace) := by
    simp only [Matrix.trace,Matrix.diag_apply]
    exact continuous_finsetSum _ fun a _ ↦ continuous_id.matrix_elem a a
  exact hTr.comp ((continuous_apply i).mul (continuous_apply (i+h)))

theorem continuous_crossoverCenterPositiveGridCoefficient {l k : ℕ} (w : ℕ→ℝ) (W : ℝ) :
    Continuous (fun x : Grid[l,k] ↦ (W:ℂ)⁻¹*crossoverCenterHermitianPositiveLagCoefficient
      (crossoverSourceFilteredHermitian (Finset.range (l+1)) w x)) :=
  continuous_const.mul (continuous_crossoverCenterHermitianPositiveLagCoefficient.comp
    (continuous_pi fun i ↦ continuous_crossoverSourceFilteredHermitian (Finset.range (l+1)) w i))

private theorem measurePreserving_centerGaussianGrid (k l : ℕ) :
    let ν := Measure.pi (fun _ : J[l] ↦ gaussianReal 0 1)
    MeasurePreserving (fun x : P[k]→(J[l]→ℝ)×(J[l]→ℝ) ↦ fun p : J[l]×P[k] ↦ (x p.2).2 p.1)
      (Measure.pi (fun _ : P[k] ↦ ν.prod ν)) μ[l,k] := by
  intro ν
  let C := (MeasurableEquiv.piCongrLeft (fun _ : P[k]×J[l] ↦ ℝ) (Equiv.prodComm J[l] P[k])).trans
    (MeasurableEquiv.curry P[k] J[l] ℝ)
  have hC : MeasurePreserving C μ[l,k] (Measure.pi (fun _ : P[k] ↦ ν)) :=
    (measurePreserving_curry_const (I:=P[k]) (J:=J[l]) (gaussianReal 0 1)).comp
    (measurePreserving_piCongrLeft (fun _ : P[k]×J[l] ↦ gaussianReal 0 1) (Equiv.prodComm J[l] P[k]))
  let _ : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hS := measurePreserving_pi (fun _ : P[k] ↦ ν.prod ν) (fun _ ↦ ν)
    (f:=fun _ ↦ Prod.snd) (fun _ ↦ measurePreserving_snd)
  exact (hC.symm C).comp hS

private theorem centerGaussianGridCoefficient_eq_reference {l k : ℕ} (w : ℕ→ℝ) {W : ℝ} (hW : 0≤W)
    (x : P[k]→(J[l]→ℝ)×(J[l]→ℝ)) :
    let Y i := crossoverCompactFrobeniusCoordinates (k+1)
      (fun p ↦ crossoverRankOneReferenceIncrement w W false (x p) i)
    (W:ℂ)⁻¹*crossoverCenterHermitianPositiveLagCoefficient
      (crossoverSourceFilteredHermitian (Finset.range (l+1)) w (fun p : J[l]×P[k] ↦ (x p.2).2 p.1))=
      crossoverCenterHermitianPositiveLagCoefficient Y := by
  intro Y
  let Z := crossoverSourceFilteredHermitian (Finset.range (l+1)) w (fun p : J[l]×P[k] ↦ (x p.2).2 p.1)
  have hZ : Y=(fun i ↦ (Real.sqrt W)⁻¹ • Z i) := by
    funext i
    change crossoverCompactFrobeniusCoordinates (k+1) _=
      (Real.sqrt W)⁻¹ • crossoverCompactFrobeniusCoordinates (k+1) _
    rw [← map_smul]
    congr 1
    funext p
    simp only [crossoverRankOneReferenceIncrement,Bool.false_eq_true,ite_false,
      crossoverFilteredCoordinate,Pi.smul_apply,smul_eq_mul]
    ring
  change _=crossoverCenterHermitianPositiveLagCoefficient Y
  rw [hZ,crossoverCenterHermitianPositiveLagCoefficient_smul,inv_pow,Real.sq_sqrt hW,Complex.ofReal_inv]

set_option maxHeartbeats 9000000 in
theorem integrable_crossoverCenterPositiveGridCoefficient {l k : ℕ} (w : ℕ→ℝ) {W : ℝ} (hW : 0≤W) :
    Integrable (fun x : Grid[l,k] ↦ (W:ℂ)⁻¹*crossoverCenterHermitianPositiveLagCoefficient
      (crossoverSourceFilteredHermitian (Finset.range (l+1)) w x)) μ[l,k] := by
  let ν := Measure.pi (fun _ : J[l] ↦ gaussianReal 0 1)
  let ρ := Measure.pi (fun _ : P[k] ↦ ν.prod ν)
  let E (x : P[k]→(J[l]→ℝ)×(J[l]→ℝ)) (p : J[l]×P[k]) := (x p.2).2 p.1
  let A (x : Grid[l,k]) := (W:ℂ)⁻¹*crossoverCenterHermitianPositiveLagCoefficient
    (crossoverSourceFilteredHermitian (Finset.range (l+1)) w x)
  have hE : MeasurePreserving E ρ μ[l,k] := measurePreserving_centerGaussianGrid k l
  apply (hE.integrable_comp (continuous_crossoverCenterPositiveGridCoefficient w W).measurable.aestronglyMeasurable).mp
  let b (x : (J[l]→ℝ)×(J[l]→ℝ)) := crossoverRankOneReferenceIncrement w W false x
  let Q x := crossoverEdgeTraceLogCoefficient (ginibreFlatAugmentedSiteEdge (l+1) 0)
    (crossoverCenterScalarPositiveLinear (b x)) (crossoverCenterScalarPositiveSecond (b x))
  have hQ : Integrable Q (ν.prod ν) := integrable_centerPositiveTraceLog_reference w hW
  have h (x : P[k]→(J[l]→ℝ)×(J[l]→ℝ)) : A (E x)=((k+1:ℕ):ℂ)*∑ p,Q (x p) := by
    let Y i := crossoverCompactFrobeniusCoordinates (k+1) (fun p ↦ b (x p) i)
    calc
      _ = crossoverCenterHermitianPositiveLagCoefficient Y := centerGaussianGridCoefficient_eq_reference w hW x
      _ = _ := (crossoverEdgeTraceLogCoefficient_center_hermitian_positive_frobenius_eq_lag
        (fun p ↦ b (x p))).symm.trans (crossoverEdgeTraceLogCoefficient_center_hermitian_positive_frobenius _)
  change Integrable (fun x ↦ A (E x)) ρ
  simp only [h]
  exact (integrable_finsetSum _ fun p _ ↦
    (measurePreserving_eval (fun _ : P[k] ↦ ν.prod ν) p).integrable_comp_of_integrable hQ).const_mul _

set_option maxHeartbeats 11500000 in
theorem tendsto_integral_norm_crossoverCenterPinnedPositiveGaussianGrid
    (k : ℕ) (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : Tendsto W atTop atTop)
    {τ : ℝ} (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let w n := crossoverPinnedScalarFilter (l n+1) (crossoverScalarARWeight 0 (l n+1))
    let A n := crossoverSourceFilteredHermitian (Finset.range (l n+1)) (w n)
    Tendsto (fun n ↦ ∫ x, ‖(W n:ℂ)⁻¹*crossoverCenterHermitianPositiveLagCoefficient (A n x)-
      ((-3*τ*((k+1:ℕ):ℝ)^3/16:ℝ):ℂ)‖ ∂μ[l n,k]) atTop (𝓝 0) := by
  intro w A
  let c : ℂ := ((-3*τ*((k+1:ℕ):ℝ)^3/16:ℝ):ℂ)
  let ν n := Measure.pi (fun _ : J[l n] ↦ gaussianReal 0 1)
  let ρ n := Measure.pi (fun _ : P[k] ↦ (ν n).prod (ν n))
  let E (n : ℕ) (x : P[k]→(J[l n]→ℝ)×(J[l n]→ℝ)) (p : J[l n]×P[k]) := (x p.2).2 p.1
  let f (n : ℕ) (x : Grid[l n,k]) := ‖(W n:ℂ)⁻¹*crossoverCenterHermitianPositiveLagCoefficient (A n x)-c‖
  have hF (n : ℕ) : Measurable (f n) :=
    ((continuous_crossoverCenterPositiveGridCoefficient (w n) (W n)).measurable.sub_const c).norm
  have hT := tendsto_integral_norm_crossoverEdgeTraceLogCoefficient_center_hermitian_positive_gaussian
    k l hl W hW hAspect
  apply hT.congr'
  filter_upwards [hW.eventually_ge_atTop 0] with n hn
  have hE : MeasurePreserving (E n) (ρ n) μ[l n,k] := measurePreserving_centerGaussianGrid k (l n)
  have hInt : (∫ x, f n (E n x) ∂ρ n)=∫ x, f n x ∂μ[l n,k] := by
    rw [← hE.map_eq,integral_map hE.measurable.aemeasurable (hF n).aestronglyMeasurable]
  rw [← hInt]
  apply integral_congr_ae
  filter_upwards with x
  let b p := crossoverRankOneReferenceIncrement (w n) (W n) false (x p)
  let Y i := crossoverCompactFrobeniusCoordinates (k+1) (fun p ↦ b p i)
  let K := ginibreFlatAugmentedSiteEdge (l n+1) 0 ⊗ₖ (1:Matrix P[k] P[k] ℂ)
  change ‖crossoverEdgeTraceLogCoefficient K (crossoverCenterPositiveMatrixLinear (fun i ↦ (1/2:ℂ) • Y i))
    (crossoverCenterSpatialCovariancePerturbation
      (fun i ↦ crossoverCenterHermitianPositiveLocalQuadratic (Y ((finRotate (l n+1)).symm i)) (Y i)))-c‖=_
  unfold K Y
  rw [crossoverEdgeTraceLogCoefficient_center_hermitian_positive_frobenius_eq_lag b]
  change _=‖(W n:ℂ)⁻¹*crossoverCenterHermitianPositiveLagCoefficient (A n (E n x))-c‖
  rw [centerGaussianGridCoefficient_eq_reference (w n) hn x]

end NHBandPoisson
