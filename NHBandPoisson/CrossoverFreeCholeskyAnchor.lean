module

public import NHBandPoisson.CrossoverFreeCholeskyConeReadout
public import NHBandPoisson.CrossoverCholeskyDriverStart

/-! The rank recursion starts the unpinned Cholesky diffusion
at the identity in every fixed rank. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "R" => C(unitInterval,ℝ)
local notation "Z[" k "]" => X[k]×R
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ (Fin k×Fin 2))

def crossoverCholeskyStateEvalAtIdentity (k : ℕ) (t : unitInterval) (x : X[k]) : Prop :=
  x.1 t=0 ∧ x.2 t=(1:M[k])

theorem measurableSet_crossoverCholeskyStateEvalAtIdentity (k : ℕ) (t : unitInterval) :
    MeasurableSet {x : X[k] | crossoverCholeskyStateEvalAtIdentity k t x} := by
  exact (measurableSet_eq_fun ((continuous_eval_const t).measurable.comp measurable_fst)
    measurable_const).inter
    (measurableSet_eq_fun ((continuous_eval_const t).measurable.comp measurable_snd)
      measurable_const)

theorem crossoverCholeskyStateEvalAtIdentity_extend (k : ℕ) (t : unitInterval)
    (x : X[k]) (hX : crossoverCholeskyStateEvalAtIdentity k t x) (b : R) (hb : b t=0)
    (f : V[k]) (hf : f t=0) :
    crossoverCholeskyStateEvalAtIdentity (k+1) t (crossoverQuadraticStateExtend k ((x,b),f)) := by
  obtain ⟨ha,hJ⟩ := hX
  constructor
  · change Fin.snoc (α:=fun _ ↦ ℝ) (x.1 t) (b t)=0
    rw [ha,hb]
    funext i
    induction i using Fin.lastCases <;> simp
  · let e : (Fin k⊕Fin 1)≃Fin (k+1) := finSumFinEquiv
    have hs : crossoverConjugateShearPath f t=0 := by
      change crossoverConjugateShearReadout (f t)=0
      rw [hf]
      ext i
      apply Complex.ext <;> simp [crossoverConjugateShearReadout]
    change ((crossoverTriangularRowMatrix k (x.2 t,b t,crossoverConjugateShearPath f t)).submatrix
      e.symm e.symm)=(1:M[k+1])
    rw [hJ,hb,hs]
    simp [crossoverTriangularRowMatrix,Matrix.fromBlocks_one,Matrix.submatrix_one_equiv]

def crossoverCholeskyStateAtIdentity (k : ℕ) (x : X[k]) : Prop :=
  crossoverCholeskyStateEvalAtIdentity k 0 x

theorem measurableSet_crossoverCholeskyStateAtIdentity (k : ℕ) :
    MeasurableSet {x : X[k] | crossoverCholeskyStateAtIdentity k x} :=
  measurableSet_crossoverCholeskyStateEvalAtIdentity k 0

theorem crossoverCholeskyStateAtIdentity_extend (k : ℕ)
    (x : X[k]) (hX : crossoverCholeskyStateAtIdentity k x) (b : R) (hb : b 0=0)
    (f : V[k]) (hf : f 0=0) :
    crossoverCholeskyStateAtIdentity (k+1) (crossoverQuadraticStateExtend k ((x,b),f)) :=
  crossoverCholeskyStateEvalAtIdentity_extend k 0 x hX b hb f hf

theorem ae_crossoverFreeCholeskyShearFiber_eval_zero (k : ℕ) {T : ℝ} (hT : 0<T) (x : Z[k]) :
    ∀ᵐ f ∂(crossoverFreeCholeskyShearFiber k hT x:Measure V[k]),f 0=0 := by
  let Q := crossoverFreeCholeskyShearFiber k hT x
  let e (f : V[k]) := f 0
  have he : Continuous e := continuous_eval_const (0:unitInterval)
  have hm := map_crossoverBrownianShearFiber_eval_zero k (T/2) _ (tendsto_crossoverFreeCholeskyShearFiber k hT x)
  have hM : (Q:Measure V[k]).map e=Measure.dirac (0:EuclideanSpace ℝ (Fin k×Fin 2)) := by
    rw [← ProbabilityMeasure.toMeasure_map,hm]
    rfl
  apply (ae_map_iff he.measurable.aemeasurable (measurableSet_eq_fun measurable_id measurable_const)).mp
  rw [hM]
  simp [ae_dirac_eq]

set_option maxHeartbeats 8900000 in
theorem ae_crossoverFreeCholeskyRankStep_atIdentity (k : ℕ) {T : ℝ} (hT : 0<T)
    (v : ℝ) (μ : ProbabilityMeasure X[k])
    (hμ : ∀ᵐ x ∂(μ:Measure X[k]),crossoverCholeskyStateAtIdentity k x) :
    ∀ᵐ x ∂(crossoverFreeCholeskyRankStep k hT v μ:Measure X[k+1]),
      crossoverCholeskyStateAtIdentity (k+1) x := by
  let d := crossoverCholeskyDiagonalFreePathLaw T v
  let ρ := μ.prod d
  let s := {x : X[k+1] | ¬crossoverCholeskyStateAtIdentity (k+1) x}
  have hs : MeasurableSet s := (measurableSet_crossoverCholeskyStateAtIdentity (k+1)).compl
  let φ : X[k+1]→ℝ≥0∞ := s.indicator (fun _ ↦ 1)
  have hφ : Measurable φ := measurable_const.indicator hs
  have hρ : ∀ᵐ p ∂(ρ:Measure Z[k]),crossoverCholeskyStateAtIdentity k p.1 ∧ p.2 0=0 := by
    rw [ProbabilityMeasure.toMeasure_prod]
    have hM : MeasurableSet {p : Z[k] | crossoverCholeskyStateAtIdentity k p.1 ∧ p.2 0=0} :=
      (measurable_fst (measurableSet_crossoverCholeskyStateAtIdentity k)).inter
        (measurableSet_eq_fun ((continuous_eval_const (0:unitInterval)).measurable.comp measurable_snd)
          measurable_const)
    apply (Measure.ae_prod_iff_ae_ae hM).mpr
    filter_upwards [hμ] with x hx
    exact (ae_crossoverCholeskyDiagonalFreePathLaw_eval_zero hT.le v).mono fun _ hb ↦ ⟨hx,hb⟩
  have h := lintegral_crossoverFreeCholeskyRankStep k hT v μ φ hφ
  have hZero : ∀ᵐ p ∂(ρ:Measure Z[k]),(∫⁻ f,φ (crossoverQuadraticStateExtend k (p,f))
      ∂(crossoverFreeCholeskyShearFiber k hT p:Measure V[k]))=0 := by
    filter_upwards [hρ] with p hp
    rw [← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [ae_crossoverFreeCholeskyShearFiber_eval_zero k hT p] with f hf
    have hAnchor := crossoverCholeskyStateAtIdentity_extend k p.1 hp.1 p.2 hp.2 f hf
    exact Set.indicator_of_notMem (not_not_intro hAnchor) _
  rw [lintegral_congr_ae hZero,lintegral_zero] at h
  apply ae_iff.mpr
  simpa only [φ,lintegral_indicator hs,lintegral_const,Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter,one_mul] using h

set_option maxHeartbeats 6900000 in
theorem ae_crossoverFreeCholeskyState_atIdentity {T : ℝ} (hT : 0<T) (v : ℕ→ℝ) (k : ℕ) :
    ∀ᵐ x ∂(crossoverFreeCholeskyState hT v k:Measure X[k+1]),
      crossoverCholeskyStateAtIdentity (k+1) x := by
  induction k with
  | zero =>
    let F (f : R) := (crossoverRankOneLogVector f,crossoverRankOnePositivePath f)
    have hF : Continuous F := continuous_crossoverRankOneLogVector.prodMk continuous_crossoverRankOnePositivePath
    change ∀ᵐ x ∂((crossoverCholeskyDiagonalFreePathLaw T (v 0)).map F:Measure X[1]),
      crossoverCholeskyStateAtIdentity 1 x
    rw [ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff hF.measurable.aemeasurable (measurableSet_crossoverCholeskyStateAtIdentity 1)).mpr
    filter_upwards [ae_crossoverCholeskyDiagonalFreePathLaw_eval_zero hT.le (v 0)] with f hf
    constructor
    · change (fun _ : Fin 1 ↦ f 0)=0
      rw [hf]
      rfl
    · ext i j
      have ij : i=j := Subsingleton.elim _ _
      subst j
      change (Real.exp (f 0):ℂ)=(1:M[1]) i i
      simp [hf]
  | succ k ih =>
    exact ae_crossoverFreeCholeskyRankStep_atIdentity (k+1) hT (v (k+1)) _ ih

theorem crossoverCholeskyConeReadout_evalAtIdentity (k : ℕ) (t : unitInterval) (x : X[k])
    (hx : crossoverCholeskyStateEvalAtIdentity k t x) :
    crossoverCholeskyConeReadout k x t=1 := by
  obtain ⟨ha,hJ⟩ := hx
  let J := crossoverPositiveShearPathWeight (k) (x,t)
  have hJ' : J=1 := by
    ext i j
    change (if i<j then 0 else if i=j then (Real.exp (x.1 t i):ℂ) else x.2 t i j)=(1:M[k]) i j
    rw [ha,hJ]
    by_cases h : i=j
    · subst j
      simp
    · simp [h]
  change J*Jᴴ=1
  simp [hJ']

theorem ae_crossoverFreeWeylConePathLaw_eval_zero {T : ℝ} (hT : 0<T) (k : ℕ) :
    ∀ᵐ x ∂(crossoverFreeWeylConePathLaw hT k:Measure C(unitInterval,M[k+1])),x 0=1 := by
  unfold crossoverFreeWeylConePathLaw crossoverFreeWeylCholeskyState
  rw [ProbabilityMeasure.toMeasure_map]
  have hMeas : MeasurableSet {x : C(unitInterval,M[k+1]) | x 0=1} :=
    (isClosed_eq (continuous_eval_const (0:unitInterval)) continuous_const).measurableSet
  apply (ae_map_iff (continuous_crossoverCholeskyConeReadout (k+1)).measurable.aemeasurable hMeas).mpr
  filter_upwards [ae_crossoverFreeCholeskyState_atIdentity hT (fun i ↦ ((k:ℝ)-2*(i:ℝ))/4) k]
    with x hx
  exact crossoverCholeskyConeReadout_evalAtIdentity (k+1) 0 x hx

end NHBandPoisson
