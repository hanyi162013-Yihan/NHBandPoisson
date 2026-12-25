module

public import NHBandPoisson.CrossoverCholeskyShearTimeScaling
public import NHBandPoisson.CrossoverFreeCholeskyRowKernel
public import NHBandPoisson.CrossoverFreeCholeskyAnchor
public import NHBandPoisson.ProbabilityMeasureContinuousKernel

/-! The free Cholesky path law extends continuously to time zero. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ (Fin k×Fin 2))
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "Z[" k "]" => (X[k]×P)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

def crossoverCholeskyDiagonalTimeFamily (v t : ℝ) : ProbabilityMeasure P :=
  (crossoverBrownianFreeDriverLaw 1).map
    (fun f : P ↦ (Real.sqrt t/2) • f+(t*v) • unitIntervalTime)

theorem continuous_crossoverCholeskyDiagonalTimeFamily (v : ℝ) :
    Continuous (crossoverCholeskyDiagonalTimeFamily v) := by
  let F (p : ℝ×P) := (Real.sqrt p.1/2) • p.2+(p.1*v) • unitIntervalTime
  have hF : Continuous F := ((Real.continuous_sqrt.comp continuous_fst).div_const _).smul continuous_snd |>.add
    ((continuous_fst.mul_const _).smul continuous_const)
  exact (continuous_probabilityMeasure_map_family hF).comp (continuous_id.prodMk continuous_const)

theorem crossoverCholeskyDiagonalTimeFamily_eq {t : ℝ} (ht : 0≤t) (v : ℝ) :
    crossoverCholeskyDiagonalTimeFamily v t=crossoverCholeskyDiagonalFreePathLaw t v := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [crossoverCholeskyDiagonalTimeFamily,crossoverCholeskyDiagonalFreePathLaw,
    crossoverBrownianFreeDriverLaw_scale ht,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext f
  change (Real.sqrt t/2) • f+(t*v) • unitIntervalTime=
    (1/2:ℝ) • (Real.sqrt t • f)+(t*v) • unitIntervalTime
  rw [smul_smul,show (1/2:ℝ)*Real.sqrt t=Real.sqrt t/2 by ring]

def crossoverFreeCholeskyRowTimeFamily (k : ℕ) (p : ℝ×Z[k]) : ProbabilityMeasure X[k+1] :=
  (crossoverFreeCholeskyShearTimeFamily k p).map (fun z ↦ crossoverQuadraticStateExtend k (p.2,z))

theorem continuous_crossoverFreeCholeskyRowTimeFamily (k : ℕ) :
    Continuous (crossoverFreeCholeskyRowTimeFamily k) := by
  let F (p : (ℝ×Z[k])×V[k]) := crossoverQuadraticStateExtend k (p.1.2,p.2)
  have hF : Continuous F := (continuous_crossoverQuadraticStateExtend k).comp (continuous_fst.snd.prodMk continuous_snd)
  exact (continuous_probabilityMeasure_map_family hF).comp
    (continuous_id.prodMk (continuous_crossoverFreeCholeskyShearTimeFamily k))

theorem crossoverFreeCholeskyRowTimeFamily_eq (k : ℕ) {t : ℝ} (ht : 0<t) (x : Z[k]) :
    (crossoverFreeCholeskyRowTimeFamily k (t,x):Measure X[k+1])=crossoverFreeCholeskyRowKernel k ht x := by
  unfold crossoverFreeCholeskyRowTimeFamily crossoverFreeCholeskyShearTimeFamily
  rw [← crossoverFreeCholeskyShearFiber_timeScale k ht x,ProbabilityMeasure.toMeasure_map,
    crossoverFreeCholeskyRowKernel_apply]

def crossoverFreeCholeskyTimeFamily (v : ℕ→ℝ) : (k : ℕ)→ℝ→ProbabilityMeasure X[k+1]
  | 0 => fun t ↦ (crossoverCholeskyDiagonalTimeFamily (v 0) t).map
      (fun f ↦ (crossoverRankOneLogVector f,crossoverRankOnePositivePath f))
  | k+1 => fun t ↦ probabilityMeasureComposeKernel
      (probabilityMeasureKernelOfContinuous _ (continuous_crossoverFreeCholeskyRowTimeFamily (k+1)))
      ((diracProba t).prod ((crossoverFreeCholeskyTimeFamily v k t).prod
        (crossoverCholeskyDiagonalTimeFamily (v (k+1)) t)))

theorem continuous_crossoverFreeCholeskyTimeFamily (v : ℕ→ℝ) (k : ℕ) :
    Continuous (crossoverFreeCholeskyTimeFamily v k) := by
  induction k with
  | zero =>
    exact (ProbabilityMeasure.continuous_map
      (continuous_crossoverRankOneLogVector.prodMk continuous_crossoverRankOnePositivePath)).comp
        (continuous_crossoverCholeskyDiagonalTimeFamily (v 0))
  | succ k ih =>
    have hProd := ProbabilityMeasure.continuous_prod.comp
      (ih.prodMk (continuous_crossoverCholeskyDiagonalTimeFamily (v (k+1))))
    have hLaw := ProbabilityMeasure.continuous_prod.comp (continuous_diracProba.prodMk hProd)
    exact (continuous_probabilityMeasureComposeKernel_of_continuous _
      (continuous_crossoverFreeCholeskyRowTimeFamily (k+1))).comp hLaw

theorem crossoverFreeCholeskyTimeFamily_eq {t : ℝ} (ht : 0<t) (v : ℕ→ℝ) (k : ℕ) :
    crossoverFreeCholeskyTimeFamily v k t=crossoverFreeCholeskyState ht v k := by
  induction k with
  | zero =>
    unfold crossoverFreeCholeskyTimeFamily crossoverFreeCholeskyState
    rw [crossoverCholeskyDiagonalTimeFamily_eq ht.le]
  | succ k ih =>
    let K := probabilityMeasureKernelOfContinuous _ (continuous_crossoverFreeCholeskyRowTimeFamily (k+1))
    let D := crossoverCholeskyDiagonalFreePathLaw t (v (k+1))
    let μ := crossoverFreeCholeskyState ht v k
    let A : Measure Z[k+1] := ((μ.prod D):Measure Z[k+1])
    let : IsProbabilityMeasure A := inferInstanceAs (IsProbabilityMeasure ((μ.prod D):Measure Z[k+1]))
    let : IsFiniteMeasure A := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
    let : SigmaFinite A := IsFiniteMeasure.toSigmaFinite A
    let J (x : Z[k+1]) := (t,x)
    have hJ : Measurable J := measurable_const.prodMk measurable_id
    apply ProbabilityMeasure.toMeasure_injective
    unfold crossoverFreeCholeskyTimeFamily
    rw [ih,crossoverCholeskyDiagonalTimeFamily_eq ht.le]
    change K ∘ₘ (((diracProba t).prod (μ.prod D)):Measure (ℝ×Z[k+1]))=
      (crossoverFreeCholeskyRankStep (k+1) ht (v (k+1)) μ:Measure X[k+2])
    rw [ProbabilityMeasure.toMeasure_prod,show ((diracProba t):Measure ℝ)=Measure.dirac t from rfl]
    change K ∘ₘ (Measure.dirac t).prod A=_
    rw [Measure.dirac_prod (ν:=A),crossoverFreeCholeskyRankStep_eq_rowKernel]
    change (A.map J).bind K=A.bind (crossoverFreeCholeskyRowKernel (k+1) ht)
    rw [Measure.bind_map hJ.aemeasurable K.measurable.aemeasurable]
    congr 1
    funext x
    exact crossoverFreeCholeskyRowTimeFamily_eq (k+1) ht x

def crossoverCholeskyIdentityPath (k : ℕ) : X[k] :=
  (0,ContinuousMap.const unitInterval (1:M[k]))

theorem crossoverCholeskyDiagonalTimeFamily_zero (v : ℝ) :
    crossoverCholeskyDiagonalTimeFamily v 0=diracProba 0 := by
  apply ProbabilityMeasure.toMeasure_injective
  unfold crossoverCholeskyDiagonalTimeFamily
  rw [ProbabilityMeasure.toMeasure_map]
  have h : (fun f : P ↦ (Real.sqrt 0/2) • f+((0:ℝ)*v) • unitIntervalTime)=(fun _ ↦ (0:P)) := by
    funext f
    rw [Real.sqrt_zero,zero_div,zero_mul,zero_smul,zero_smul,zero_add]
  rw [h,Measure.map_const,measure_univ,one_smul]
  rfl

theorem crossoverFreeCholeskyRowTimeFamily_zero (k : ℕ) (x : Z[k]) :
    crossoverFreeCholeskyRowTimeFamily k (0,x)=diracProba (crossoverQuadraticStateExtend k (x,0)) := by
  apply ProbabilityMeasure.toMeasure_injective
  unfold crossoverFreeCholeskyRowTimeFamily
  rw [crossoverFreeCholeskyShearTimeFamily_zero,ProbabilityMeasure.toMeasure_map]
  change (Measure.dirac (0:V[k])).map (fun z ↦ crossoverQuadraticStateExtend k (x,z))=_
  have h : Measurable (fun z : V[k] ↦ crossoverQuadraticStateExtend k (x,z)) :=
    (continuous_crossoverQuadraticStateExtend k).measurable.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_dirac' h]
  rfl

theorem crossoverCholeskyIdentityPath_extend (k : ℕ) :
    crossoverQuadraticStateExtend k ((crossoverCholeskyIdentityPath k,0),0)=crossoverCholeskyIdentityPath (k+1) := by
  have h (t : unitInterval) : crossoverCholeskyStateEvalAtIdentity (k+1) t
      (crossoverQuadraticStateExtend k ((crossoverCholeskyIdentityPath k,0),0)) :=
    crossoverCholeskyStateEvalAtIdentity_extend k t _ ⟨rfl,rfl⟩ 0 rfl 0 rfl
  exact Prod.ext
    (ContinuousMap.ext fun t ↦ (h t).1)
    (ContinuousMap.ext fun t ↦ (h t).2)

theorem crossoverFreeCholeskyTimeFamily_zero (v : ℕ→ℝ) (k : ℕ) :
    crossoverFreeCholeskyTimeFamily v k 0=diracProba (crossoverCholeskyIdentityPath (k+1)) := by
  induction k with
  | zero =>
    let F (f : P) := (crossoverRankOneLogVector f,crossoverRankOnePositivePath f)
    have hF : Measurable F :=
      (continuous_crossoverRankOneLogVector.prodMk continuous_crossoverRankOnePositivePath).measurable
    apply ProbabilityMeasure.toMeasure_injective
    change ((crossoverCholeskyDiagonalTimeFamily (v 0) 0).map F:Measure X[1])=_
    rw [crossoverCholeskyDiagonalTimeFamily_zero,ProbabilityMeasure.toMeasure_map]
    change (Measure.dirac (0:P)).map F=_
    rw [Measure.map_dirac' hF]
    congr 1
    apply Prod.ext
    · rfl
    · apply ContinuousMap.ext
      intro t
      ext i j
      have hi : i.val<1 := i.isLt
      have hj : j.val<1 := j.isLt
      have hij : i=j := Fin.ext (by omega)
      subst j
      change (Real.exp 0:ℂ)=(1:M[1]) i i
      simp
  | succ k ih =>
    let K := probabilityMeasureKernelOfContinuous _ (continuous_crossoverFreeCholeskyRowTimeFamily (k+1))
    let x := crossoverCholeskyIdentityPath (k+1)
    apply ProbabilityMeasure.toMeasure_injective
    unfold crossoverFreeCholeskyTimeFamily
    rw [ih,crossoverCholeskyDiagonalTimeFamily_zero]
    change K ∘ₘ ((diracProba (0:ℝ)).prod ((diracProba x).prod (diracProba (0:P))):Measure (ℝ×Z[k+1]))=_
    rw [ProbabilityMeasure.toMeasure_prod,ProbabilityMeasure.toMeasure_prod]
    change ((Measure.dirac (0:ℝ)).prod ((Measure.dirac x).prod (Measure.dirac (0:P)))).bind K=_
    rw [Measure.dirac_prod_dirac,Measure.dirac_prod_dirac,Measure.dirac_bind K.measurable]
    change (crossoverFreeCholeskyRowTimeFamily (k+1) (0,(x,0)):Measure X[k+2])=_
    rw [crossoverFreeCholeskyRowTimeFamily_zero,crossoverCholeskyIdentityPath_extend]

end NHBandPoisson
