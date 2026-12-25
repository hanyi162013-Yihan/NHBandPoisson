module

public import NHBandPoisson.CrossoverCholeskyJointEndpointRow
public import NHBandPoisson.CrossoverCholeskySequentialReturn

/-! The complete sequential endpoint density integrates to the
free triangular path law. Its value at zero is the weighted cyclic
law times the product of all Gaussian return factors. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "R[" k "]" => Matrix (Fin k×Fin 2) (Fin k×Fin 2) ℝ
local notation "E[" k "]" => EuclideanSpace ℝ (Fin k×Fin 2)

abbrev crossoverCholeskyEndpointSpace : ℕ→Type
  | 0 => ℝ
  | k+1 => crossoverCholeskyEndpointSpace k × (ℝ×E[k+1])

local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k

@[reducible] instance crossoverCholeskyEndpointSpace_measurableSpace : (k : ℕ)→MeasurableSpace Y[k]
  | 0 => inferInstanceAs (MeasurableSpace ℝ)
  | k+1 => @Prod.instMeasurableSpace _ _
      (crossoverCholeskyEndpointSpace_measurableSpace k) inferInstance

def crossoverCholeskyEndpointVolume : (k : ℕ)→Measure Y[k]
  | 0 => (volume:Measure ℝ)
  | k+1 => (crossoverCholeskyEndpointVolume k).prod ((volume:Measure ℝ).prod (volume:Measure E[k+1]))

instance (k : ℕ) : SFinite (crossoverCholeskyEndpointVolume k) := by
  induction k with
  | zero => change SFinite (volume:Measure ℝ); infer_instance
  | succ k ih =>
    let _ := ih
    unfold crossoverCholeskyEndpointVolume
    infer_instance

def crossoverCholeskyEndpointZero : (k : ℕ)→Y[k]
  | 0 => (0:ℝ)
  | k+1 => (crossoverCholeskyEndpointZero k,((0:ℝ),(0:E[k+1])))

def crossoverCholeskyEndpointDensityKernel {T : ℝ} (hT : 0<T) (v : ℕ→ℝ) :
    (k : ℕ)→Kernel Y[k] X[k+1]
  | 0 => (crossoverCholeskyDiagonalEndpointDensityKernel T (v 0)).map
      (fun f ↦ (crossoverRankOneLogVector f,crossoverRankOnePositivePath f))
  | k+1 => crossoverCholeskyJointEndpointRowKernel (k+1) (Nat.succ_pos k) hT (v (k+1)) ∘ₖ
      (((crossoverCholeskyEndpointDensityKernel hT v k) ∥ₖ
        (Kernel.id : Kernel (ℝ×E[k+1]) (ℝ×E[k+1]))).map
          (fun p : X[k+1]×(ℝ×E[k+1]) ↦ ((p.1,p.2.1),p.2.2)))

instance (k : ℕ) {T : ℝ} (hT : 0<T) (v : ℕ→ℝ) :
    IsSFiniteKernel (crossoverCholeskyEndpointDensityKernel hT v k) := by
  induction k with
  | zero => unfold crossoverCholeskyEndpointDensityKernel; infer_instance
  | succ k ih =>
    let _ := ih
    unfold crossoverCholeskyEndpointDensityKernel
    infer_instance

theorem crossoverCholeskyEndpointDensityKernel_succ_apply {T : ℝ} (hT : 0<T) (v : ℕ→ℝ)
    (k : ℕ) (p : Y[k]×(ℝ×E[k+1])) :
    crossoverCholeskyEndpointDensityKernel hT v (k+1) p=
      (crossoverCholeskyEndpointDensityKernel hT v k p.1).bind
        (fun x ↦ crossoverCholeskyJointEndpointRowKernel (k+1) (Nat.succ_pos k) hT (v (k+1)) ((x,p.2.1),p.2.2)) := by
  let F (q : X[k+1]×(ℝ×E[k+1])) := ((q.1,q.2.1),q.2.2)
  let K := crossoverCholeskyJointEndpointRowKernel (k+1) (Nat.succ_pos k) hT (v (k+1))
  let μ := crossoverCholeskyEndpointDensityKernel hT v k p.1
  let J (x : X[k+1]) := (x,p.2)
  have hF : Measurable F := (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  have hJ : Measurable J := measurable_id.prodMk measurable_const
  conv_lhs => rw [crossoverCholeskyEndpointDensityKernel]
  rw [Kernel.comp_apply,Kernel.map_apply _ hF,Kernel.parallelComp_apply,Kernel.id_apply,Measure.prod_dirac]
  change ((μ.map J).map F).bind K=_
  rw [Measure.map_map hF hJ,Measure.bind_map (hF.comp hJ).aemeasurable K.measurable.aemeasurable]
  rfl

theorem crossoverCholeskyEndpointDensityKernel_integrates {T : ℝ} (hT : 0<T) (v : ℕ→ℝ) (k : ℕ) :
    crossoverCholeskyEndpointDensityKernel hT v k ∘ₘ crossoverCholeskyEndpointVolume k=
      (crossoverFreeCholeskyState hT v k:Measure X[k+1]) := by
  induction k with
  | zero =>
    let F (f : P) := (crossoverRankOneLogVector f,crossoverRankOnePositivePath f)
    have hF : Measurable F :=
      (continuous_crossoverRankOneLogVector.prodMk continuous_crossoverRankOnePositivePath).measurable
    unfold crossoverCholeskyEndpointDensityKernel crossoverCholeskyEndpointVolume crossoverFreeCholeskyState
    rw [← Measure.map_comp _ _ hF,← crossoverCholeskyDiagonalFreePathLaw_eq_endpointDensityKernel hT (v 0),
      ProbabilityMeasure.toMeasure_map]
  | succ k ih =>
    let K := crossoverCholeskyJointEndpointRowKernel (k+1) (Nat.succ_pos k) hT (v (k+1))
    let κ := crossoverCholeskyEndpointDensityKernel hT v k
    let μ := (crossoverFreeCholeskyState hT v k:Measure X[k+1])
    let A := (volume:Measure ℝ).prod (volume:Measure E[k+1])
    let F (q : X[k+1]×(ℝ×E[k+1])) := ((q.1,q.2.1),q.2.2)
    have hF : Measurable F := (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
    unfold crossoverCholeskyEndpointDensityKernel crossoverCholeskyEndpointVolume crossoverFreeCholeskyState
    rw [crossoverFreeCholeskyRankStep_eq_rowKernel,ProbabilityMeasure.toMeasure_prod,← Measure.comp_assoc,
      ← Measure.map_comp _ _ hF,← Measure.prod_comp_left,ih]
    let J (p : X[k+1]×P) := crossoverFreeCholeskyRowKernel (k+1) hT p
    let D := (crossoverCholeskyDiagonalFreePathLaw T (v (k+1)):Measure P)
    change ((μ.prod A).map F).bind K=(μ.prod D).bind J
    rw [Measure.bind_map hF.aemeasurable K.measurable.aemeasurable]
    ext s hs
    have hK : Measurable (K ∘ F) := K.measurable.comp hF
    have hJ : Measurable J := (crossoverFreeCholeskyRowKernel (k+1) hT).measurable
    change ((μ.prod A).bind (K ∘ F)) s=((μ.prod D).bind J) s
    rw [Measure.bind_apply hs hK.aemeasurable,Measure.bind_apply hs hJ.aemeasurable]
    have hKs : Measurable (fun p : X[k+1]×(ℝ×E[k+1]) ↦ K (F p) s) := (K.measurable_coe hs).comp hF
    have hJs : Measurable (fun p : X[k+1]×P ↦ J p s) := (crossoverFreeCholeskyRowKernel (k+1) hT).measurable_coe hs
    change (∫⁻ p,K (F p) s ∂μ.prod A)=∫⁻ p,J p s ∂μ.prod D
    rw [lintegral_prod _ hKs.aemeasurable,lintegral_prod _ hJs.aemeasurable]
    apply lintegral_congr
    intro x
    have hL : Measurable (fun p : ℝ×E[k+1] ↦ K (F (x,p))) :=
      hK.comp (measurable_const.prodMk measurable_id)
    have hR : Measurable (fun b : P ↦ J (x,b)) := hJ.comp (measurable_const.prodMk measurable_id)
    rw [← Measure.bind_apply hs hL.aemeasurable,← Measure.bind_apply hs hR.aemeasurable]
    exact congrArg (fun m : Measure X[k+2] ↦ m s)
      (crossoverCholeskyJointEndpointRowKernel_integrates (k+1) (Nat.succ_pos k) hT (v (k+1)) x)

def crossoverCholeskyEndpointReturnFactor (T : ℝ) (v : ℕ→ℝ) : ℕ→ℝ≥0∞
  | 0 => gaussianPDF (T*v 0) (T/4).toNNReal 0
  | k+1 => crossoverCholeskyEndpointReturnFactor T v k *
      (gaussianPDF (T*v (k+1)) (T/4).toNNReal 0 *
        ENNReal.ofReal (crossoverShearEndpointDensity ((T/2) • (1:R[k+1])) 0))

theorem crossoverCholeskyEndpointDensityKernel_zero {T : ℝ} (hT : 0<T) (v : ℕ→ℝ) (k : ℕ) :
    crossoverCholeskyEndpointDensityKernel hT v k (crossoverCholeskyEndpointZero k)=
      crossoverCholeskyEndpointReturnFactor T v k • crossoverWeightedCholeskyState hT k := by
  induction k with
  | zero =>
    let F (f : P) := (crossoverRankOneLogVector f,crossoverRankOnePositivePath f)
    have hF : Measurable F :=
      (continuous_crossoverRankOneLogVector.prodMk continuous_crossoverRankOnePositivePath).measurable
    unfold crossoverCholeskyEndpointDensityKernel crossoverCholeskyEndpointZero
      crossoverCholeskyEndpointReturnFactor crossoverWeightedCholeskyState
    rw [Kernel.map_apply _ hF,crossoverCholeskyDiagonalEndpointDensityKernel_zero,
      Measure.map_smul _ hF.aemeasurable]
  | succ k ih =>
    let B := (crossoverCholeskyDiagonalBridgeLaw T:Measure P)
    let K := crossoverWeightedCholeskyRowKernel (k+1) (Nat.succ_pos k) hT
    let W := K ∘ₖ (Kernel.id ×ₖ Kernel.const X[k+1] B)
    let G (x : X[k+1]) := crossoverCholeskyJointEndpointRowKernel (k+1) (Nat.succ_pos k) hT
      (v (k+1)) ((x,0),0)
    let μ := crossoverWeightedCholeskyState hT k
    let d := crossoverCholeskyEndpointReturnFactor T v k
    let e := gaussianPDF (T*v (k+1)) (T/4).toNNReal 0 *
      ENNReal.ofReal (crossoverShearEndpointDensity ((T/2) • (1:R[k+1])) 0)
    have hG : Measurable G := (crossoverCholeskyJointEndpointRowKernel _ _ hT _).measurable.comp
      ((measurable_id.prodMk measurable_const).prodMk measurable_const)
    have hW (x : X[k+1]) : W x=B.bind (fun b ↦ K (x,b)) := by
      have hJ : Measurable (Prod.mk x : P→X[k+1]×P) := measurable_const.prodMk measurable_id
      unfold W
      rw [Kernel.comp_apply,Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,Measure.dirac_prod]
      change (B.map (Prod.mk x)).bind K=_
      rw [Measure.bind_map hJ.aemeasurable K.measurable.aemeasurable]
    have hPair : W ∘ₘ μ=K ∘ₘ (μ.prod B) := by
      let L := Kernel.id ×ₖ Kernel.const X[k+1] B
      unfold W
      rw [← Measure.comp_assoc]
      change K ∘ₘ (L ∘ₘ μ)=K ∘ₘ (μ.prod B)
      congr 1
      ext s hs
      rw [Measure.bind_apply hs L.measurable.aemeasurable,Measure.prod_apply hs]
      apply lintegral_congr
      intro x
      unfold L
      have hJ : Measurable (Prod.mk x : P→X[k+1]×P) := measurable_const.prodMk measurable_id
      rw [Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,Measure.dirac_prod,Measure.map_apply hJ hs]
    rw [crossoverCholeskyEndpointZero,crossoverCholeskyEndpointDensityKernel_succ_apply,ih]
    change (d • μ).bind G=(d*e) • (K ∘ₘ (μ.prod B))
    rw [Measure.bind_smul d μ hG.aemeasurable,← smul_smul,← hPair]
    congr 1
    ext s hs
    rw [Measure.bind_apply hs hG.aemeasurable,Measure.smul_apply,smul_eq_mul,
      show W ∘ₘ μ=μ.bind W from rfl,Measure.bind_apply hs W.measurable.aemeasurable]
    rw [← lintegral_const_mul e (W.measurable_coe hs)]
    apply lintegral_congr
    intro x
    rw [show G x=e • W x by rw [hW]; exact crossoverCholeskyJointEndpointRowKernel_zero _ _ hT _ _,
      Measure.smul_apply,smul_eq_mul]

theorem toReal_crossoverCholeskyEndpointReturnFactor (T : ℝ) (v : ℕ→ℝ) (k : ℕ) :
    (crossoverCholeskyEndpointReturnFactor T v k).toReal=
      (∏ i : Fin (k+1),gaussianPDFReal (T*v i.val) (T/4).toNNReal 0) *
        ∏ i : Fin (k+1),crossoverShearEndpointDensity ((T/2) • (1:R[i.val])) 0 := by
  have hDiag (i : ℕ) : (gaussianPDF (T*v i) (T/4).toNNReal 0).toReal=
      gaussianPDFReal (T*v i) (T/4).toNNReal 0 :=
    ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)
  have hShear (i : ℕ) : 0≤crossoverShearEndpointDensity ((T/2) • (1:R[i])) 0 := by
    unfold crossoverShearEndpointDensity
    positivity
  induction k with
  | zero =>
    have hZero : crossoverShearEndpointDensity ((T/2) • (1:R[0])) 0=1 := by
      simp [crossoverShearEndpointDensity,Matrix.det_isEmpty]
    simp [crossoverCholeskyEndpointReturnFactor,hZero,hDiag]
  | succ k ih =>
    rw [crossoverCholeskyEndpointReturnFactor,ENNReal.toReal_mul,ih,ENNReal.toReal_mul,
      hDiag,ENNReal.toReal_ofReal (hShear (k+1)),
      Fin.prod_univ_castSucc (fun i : Fin (k+2) ↦ gaussianPDFReal (T*v i.val) (T/4).toNNReal 0),
      Fin.prod_univ_castSucc (fun i : Fin (k+2) ↦ crossoverShearEndpointDensity ((T/2) • (1:R[i.val])) 0)]
    simp only [Fin.val_castSucc,Fin.val_last]
    ring

theorem crossoverWeylCholeskyEndpointDensityKernel_zero_mass {T : ℝ} (hT : 0<T) (k : ℕ) :
    let r := k+1
    let v (i : ℕ) := ((k:ℝ)-2*i)/4
    ((crossoverCholeskyEndpointDensityKernel hT v k (crossoverCholeskyEndpointZero k)) Set.univ).toReal /
      (2:ℝ)^(r+ginibreTriangularDimension r)=crossoverCholeskySequentialReturn hT k := by
  intro r v
  rw [crossoverCholeskyEndpointDensityKernel_zero,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    toReal_crossoverCholeskyEndpointReturnFactor]
  have hv (i : Fin r) : v i.val=crossoverCholeskyDiagonalWeylDrift r i := by
    rw [crossoverCholeskyDiagonalWeylDrift_eq_coordinateDrift]
    unfold v r
    push_cast
    ring
  simp only [hv,crossoverCholeskySequentialReturn]
  ring

end NHBandPoisson
