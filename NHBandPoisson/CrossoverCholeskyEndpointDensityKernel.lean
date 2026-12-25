module

public import NHBandPoisson.CrossoverCholeskyEndpointKernels
public import Mathlib.Probability.Kernel.WithDensity

/-! For each row the endpoint Gaussian density is absorbed into
the conditional bridge kernel. Integration over endpoint volume
recovers the free row. At zero this is the cyclic weighted row
times the flat endpoint density. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "E[" k "]" => EuclideanSpace ℝ (Fin k×Fin 2)
local notation "R[" k "]" => Matrix (Fin k×Fin 2) (Fin k×Fin 2) ℝ
local notation "Z[" k "]" => (X[k]×P)

def crossoverCholeskyRowEndpointDensity (k : ℕ) {T : ℝ} (hT : 0<T) (p : Z[k]×E[k]) : ℝ :=
  crossoverShearEndpointDensity
    (crossoverMatrixRowEndpointCrossMoment (crossoverFreeCholeskyShearFiber k hT p.1) 1) p.2

theorem continuous_crossoverCholeskyRowEndpointDensity (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T) :
    Continuous (crossoverCholeskyRowEndpointDensity k hT) := by
  obtain ⟨hC,hPos⟩ := crossoverFreeCholeskyShearFiber_endpointCovariance k hk hT
  let A (p : Z[k]×E[k]) := crossoverMatrixRowEndpointCrossMoment (crossoverFreeCholeskyShearFiber k hT p.1) 1
  have hA : Continuous A := ((continuous_eval_const (1:unitInterval)).comp hC).comp continuous_fst
  have hInv : Continuous (fun p ↦ (A p)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hDet : (A p).det≠0 := (hPos p.1).det_pos.ne'
    apply (continuousAt_matrix_inv (A p) ?_).comp (f:=A) hA.continuousAt
    rw [show (Ring.inverse : ℝ→ℝ)=Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hDet
  have hCoeff : Continuous (fun p ↦ (Real.sqrt (A p).det)⁻¹) :=
    (Real.continuous_sqrt.comp hA.matrix_det).inv₀
      (fun p ↦ (Real.sqrt_pos.mpr (hPos p.1).det_pos).ne')
  have hY : Continuous (fun p : Z[k]×E[k] ↦ p.2.ofLp) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin k×Fin 2 ↦ ℝ)).comp continuous_snd
  have hQ := hY.dotProduct (hInv.matrix_mulVec hY)
  unfold crossoverCholeskyRowEndpointDensity crossoverShearEndpointDensity
  exact (hCoeff.mul continuous_const).mul (Real.continuous_exp.comp (hQ.neg.div_const 2))

def crossoverCholeskyRowEndpointDensityKernel (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T) :
    Kernel (Z[k]×E[k]) X[k+1] :=
  (crossoverPinnedCholeskyRowKernel k hk hT).withDensity
    (fun x _ ↦ ENNReal.ofReal (crossoverCholeskyRowEndpointDensity k hT x))

instance crossoverCholeskyRowEndpointDensityKernel_isSFiniteKernel (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T) :
    IsSFiniteKernel (crossoverCholeskyRowEndpointDensityKernel k hk hT) :=
  Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ ENNReal.ofReal_ne_top

theorem crossoverCholeskyRowEndpointDensityKernel_apply (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T)
    (p : Z[k]×E[k]) :
    crossoverCholeskyRowEndpointDensityKernel k hk hT p=
      ENNReal.ofReal (crossoverCholeskyRowEndpointDensity k hT p) • crossoverPinnedCholeskyRowKernel k hk hT p := by
  have hD : Measurable (fun q : (Z[k]×E[k])×X[k+1] ↦
      ENNReal.ofReal (crossoverCholeskyRowEndpointDensity k hT q.1)) :=
    (continuous_crossoverCholeskyRowEndpointDensity k hk hT).measurable.ennreal_ofReal.comp measurable_fst
  unfold crossoverCholeskyRowEndpointDensityKernel
  rw [Kernel.withDensity_apply _ hD,withDensity_const]

theorem crossoverCholeskyRowEndpointDensityKernel_zero (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T)
    (x : Z[k]) :
    crossoverCholeskyRowEndpointDensityKernel k hk hT (x,0)=
      ENNReal.ofReal (crossoverShearEndpointDensity ((T/2) • (1:R[k])) 0) •
        crossoverWeightedCholeskyRowKernel k hk hT x := by
  let A := crossoverMatrixRowEndpointCrossMoment (crossoverFreeCholeskyShearFiber k hT x) 1
  let B := (T/2) • (1:R[k])
  have hB : B.PosDef := Matrix.PosDef.one.smul (by positivity)
  have hFlat : 0<crossoverShearEndpointDensity B 0 := by
    unfold crossoverShearEndpointDensity
    have hDet := hB.det_pos
    positivity
  rw [crossoverCholeskyRowEndpointDensityKernel_apply,crossoverWeightedCholeskyRowKernel_apply]
  change ENNReal.ofReal (crossoverShearEndpointDensity A 0) • _ =
    ENNReal.ofReal (crossoverShearEndpointDensity B 0) •
      (ENNReal.ofReal (crossoverGaussianReturnDensityRatio B A) • _)
  rw [smul_smul,← ENNReal.ofReal_mul hFlat.le,← crossoverShearEndpointDensity_zero_ratio hB.posSemidef,
    mul_div_cancel₀ _ hFlat.ne']

theorem crossoverFreeCholeskyRowKernel_eq_endpointDensityKernel (k : ℕ) (hk : 0<k) {T : ℝ}
    (hT : 0<T) (x : Z[k]) :
    crossoverFreeCholeskyRowKernel k hT x=(volume:Measure E[k]).bind
      (fun y ↦ crossoverCholeskyRowEndpointDensityKernel k hk hT (x,y)) := by
  let G := crossoverCholeskyRowEndpointDensityKernel k hk hT
  let K := crossoverPinnedCholeskyRowKernel k hk hT
  let A := (T/2) • crossoverBrownianShearIntegratedGram k (fun u ↦ crossoverTriangularShearWeight k (x,u))
  have hJ : Measurable (Prod.mk x : E[k]→Z[k]×E[k]) := measurable_const.prodMk measurable_id
  have hG : Measurable (fun y ↦ G (x,y)) := G.measurable.comp hJ
  have hCov : crossoverMatrixRowEndpointCrossMoment (crossoverFreeCholeskyShearFiber k hT x) 1=A :=
    crossoverBrownianShearFiber_endpoint_gram k (half_pos hT) _
      ((continuous_crossoverTriangularShearWeight k).comp (continuous_const.prodMk continuous_id))
      (tendsto_crossoverFreeCholeskyShearFiber k hT x)
  have hD : Measurable (fun y : E[k] ↦ ENNReal.ofReal (crossoverShearEndpointDensity A y)) := by
    have h : Measurable (fun y : E[k] ↦ ENNReal.ofReal (crossoverCholeskyRowEndpointDensity k hT (x,y))) :=
      ((continuous_crossoverCholeskyRowEndpointDensity k hk hT).measurable.comp hJ).ennreal_ofReal
    simpa only [crossoverCholeskyRowEndpointDensity,hCov] using h
  ext s hs
  rw [crossoverFreeCholeskyRowKernel_eq_pinnedKernel k hk hT,Kernel.comp_apply' _ _ _ hs,
    Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod]
  change (∫⁻ z,K z s ∂(crossoverCholeskyShearEndpointKernel k hT x).map (Prod.mk x))=
    ((volume:Measure E[k]).bind (fun y ↦ G (x,y))) s
  have hsK : Measurable (fun y : E[k] ↦ K (x,y) s) := (K.measurable_coe hs).comp hJ
  rw [lintegral_map (K.measurable_coe hs) hJ,Measure.bind_apply hs hG.aemeasurable,
    crossoverCholeskyShearEndpointKernel_apply k hk hT x]
  change (∫⁻ y,K (x,y) s ∂(volume:Measure E[k]).withDensity
    (fun y ↦ ENNReal.ofReal (crossoverShearEndpointDensity A y)))=_
  rw [lintegral_withDensity_eq_lintegral_mul (volume:Measure E[k]) hD hsK]
  apply lintegral_congr
  intro y
  rw [crossoverCholeskyRowEndpointDensityKernel_apply,Measure.smul_apply,smul_eq_mul]
  change ENNReal.ofReal (crossoverShearEndpointDensity A y) * K (x,y) s =
    ENNReal.ofReal (crossoverShearEndpointDensity
      (crossoverMatrixRowEndpointCrossMoment (crossoverFreeCholeskyShearFiber k hT x) 1) y) * K (x,y) s
  rw [hCov]

end NHBandPoisson
