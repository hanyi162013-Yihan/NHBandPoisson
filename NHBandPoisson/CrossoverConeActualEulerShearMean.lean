module

public import NHBandPoisson.CrossoverConeActualEulerRescaling
public import NHBandPoisson.CrossoverBrownianShearEndpointDensity
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! The row-endpoint kernels are centered Gaussian conditional on the
preceding rows and the new diagonal driver. Consequently every actual
shear coordinate has zero mean. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "K[" k "]" => GinibreHermitianComponent k
local notation "E[" k "]" => EuclideanSpace ℝ K[k]
local notation "R[" k "]" => EuclideanSpace ℝ (Fin k × Fin 2)
local notation "V[" k "]" => C(unitInterval,R[k])
local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × C(unitInterval,Fin k → Fin k → ℂ)
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k
local notation "Z[" k "]" => X[k+1] × Y[k]
local notation "I[" k "]" => ℝ × (Z[k] × P)

private theorem integral_crossoverFreeCholeskyShearFiber_endpoint (k : ℕ)
    (x : X[k] × P) (d : Fin k × Fin 2) :
    (∫ z : V[k], (z 1) d ∂(crossoverFreeCholeskyShearFiber k zero_lt_one x : Measure V[k])) = 0 := by
  let Q := crossoverFreeCholeskyShearFiber k zero_lt_one x
  let L : R[k] →L[ℝ] ℝ := EuclideanSpace.proj d
  let w := fun t ↦ crossoverTriangularShearWeight k (x,t)
  have hw : Continuous w := by
    exact (continuous_crossoverTriangularShearWeight k).comp (continuous_const.prodMk continuous_id)
  have hEnd : Q.map (fun z : V[k] ↦ z 1) =
      zeroMeanMultivariateGaussianLaw ((1/2 : ℝ) • crossoverBrownianShearIntegratedGram k w) :=
    map_crossoverBrownianShearFiber_endpoint k (by norm_num : (0:ℝ) < 1/2) w hw
      (tendsto_crossoverFreeCholeskyShearFiber k zero_lt_one x)
  have hMap := integral_map (μ := (Q : Measure V[k])) (continuous_eval_const (1:unitInterval)).measurable.aemeasurable
    L.continuous.aestronglyMeasurable
  change (∫ z, L (id z) ∂(Q.map (fun z : V[k] ↦ z 1) : Measure R[k])) =
    ∫ z, L (z 1) ∂(Q : Measure V[k]) at hMap
  change (∫ z, L (z 1) ∂(Q : Measure V[k])) = 0
  rw [← hMap,hEnd]
  change (∫ z, L (id z) ∂multivariateGaussian (0 : R[k])
    ((1/2 : ℝ) • crossoverBrownianShearIntegratedGram k w)) = 0
  rw [L.integral_comp_comm IsGaussian.integrable_id]
  simp only [id_eq,integral_id_multivariateGaussian,map_zero]

private theorem map_normalized_endpoint_leading
    (v : ℕ → ℝ) (k : ℕ) (T : ℝ) :
    (crossoverFreeCholeskyTangentCoordinates v (k+1) T : Measure Z[k+1]).map (fun z ↦ z.2.1) =
      (crossoverFreeCholeskyTangentCoordinates v k T : Measure Z[k]).map Prod.snd := by
  let K₀ := probabilityMeasureKernelOfContinuous _ (continuous_crossoverFreeCholeskyTangentCoordinateStep k)
  let Q := crossoverFreeCholeskyTangentCoordinates v k T
  let D := crossoverCholeskyNormalizedDiagonalFamily (v (k+1)) T
  let μ := ((diracProba T).prod (Q.prod D) : Measure I[k])
  let A (z : Z[k+1]) := z.2.1
  let B (p : I[k]) := p.2.1.2
  have hA : Measurable A := measurable_fst.comp measurable_snd
  have hB : Measurable B := measurable_snd.comp (measurable_fst.comp measurable_snd)
  change (μ.bind K₀).map A = _
  rw [Measure.map_bind K₀.measurable.aemeasurable hA.aemeasurable]
  have hp (p : I[k]) : (K₀ p).map A = Measure.dirac (B p) := by
    let F (z : V[k+1]) :=
      (crossoverQuadraticStateExtend (k+1) ((p.2.1.1,Real.sqrt p.1 • p.2.2),Real.sqrt p.1 • z),
        (p.2.1.2,(p.2.2 1,z 1)))
    have hS : Continuous (fun z : V[k+1] ↦ Real.sqrt p.1 • z) := continuous_id.const_smul (Real.sqrt p.1)
    have hF : Measurable F := by
      apply Measurable.prodMk
      · exact (continuous_crossoverQuadraticStateExtend (k+1)).measurable.comp
          (measurable_const.prodMk hS.measurable)
      · exact measurable_const.prodMk (measurable_const.prodMk (continuous_eval_const (1:unitInterval)).measurable)
    change ((crossoverFreeCholeskyShearFiber (k+1) zero_lt_one
      (p.2.1.1,Real.sqrt p.1 • p.2.2)).map F : Measure Z[k+1]).map A = _
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_map hA hF]
    change Measure.map (fun _ : V[k+1] ↦ B p) _ = _
    simp
  rw [Measure.bind_congr_right (ae_of_all _ hp),Measure.bind_dirac_eq_map μ hB]
  unfold μ
  simp only [ProbabilityMeasure.toMeasure_prod]
  change ((Measure.dirac T).prod ((Q : Measure Z[k]).prod (D : Measure P))).map
    ((Prod.snd ∘ Prod.fst) ∘ Prod.snd) = _
  rw [← Measure.map_map (measurable_snd.comp measurable_fst) measurable_snd,
    ← Measure.map_map measurable_snd measurable_fst,
    Measure.map_snd_prod,measure_univ,one_smul,Measure.map_fst_prod,measure_univ,one_smul]

private theorem integral_normalized_endpoint_last_shear (v : ℕ → ℝ) (k : ℕ) (T : ℝ)
    (d : Fin (k+1) × Fin 2)
    (hI : Integrable (fun z : Z[k+1] ↦ z.2.2.2 d) (crossoverFreeCholeskyTangentCoordinates v (k+1) T)) :
    (∫ z : Z[k+1], z.2.2.2 d ∂(crossoverFreeCholeskyTangentCoordinates v (k+1) T : Measure Z[k+1])) = 0 := by
  let K₀ := probabilityMeasureKernelOfContinuous _ (continuous_crossoverFreeCholeskyTangentCoordinateStep k)
  let Q := crossoverFreeCholeskyTangentCoordinates v k T
  let D := crossoverCholeskyNormalizedDiagonalFamily (v (k+1)) T
  let μ := ((diracProba T).prod (Q.prod D) : Measure I[k])
  let L : Kernel Unit I[k] := Kernel.const Unit μ
  let B (z : Z[k+1]) := z.2.2.2 d
  have hB : Measurable B := (EuclideanSpace.proj d).continuous.measurable.comp
    (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hComp : (K₀ ∘ₖ L) () = (crossoverFreeCholeskyTangentCoordinates v (k+1) T : Measure Z[k+1]) := by
    rw [Kernel.comp_apply,Kernel.const_apply]
    rfl
  change Integrable B _ at hI
  rw [← hComp] at hI
  change (∫ z,B z ∂(crossoverFreeCholeskyTangentCoordinates v (k+1) T : Measure Z[k+1])) = _
  rw [← hComp,Kernel.integral_comp hI]
  suffices h : ∀ p : I[k], (∫ z,B z ∂K₀ p) = 0 by simp only [h,integral_zero]
  intro p
  let w := (p.2.1.1,Real.sqrt p.1 • p.2.2)
  let F (z : V[k+1]) :=
    (crossoverQuadraticStateExtend (k+1) (w,Real.sqrt p.1 • z),(p.2.1.2,(p.2.2 1,z 1)))
  have hS : Continuous (fun z : V[k+1] ↦ Real.sqrt p.1 • z) := continuous_id.const_smul (Real.sqrt p.1)
  have hF : Measurable F := by
    apply Measurable.prodMk
    · exact (continuous_crossoverQuadraticStateExtend (k+1)).measurable.comp
        (measurable_const.prodMk hS.measurable)
    · exact measurable_const.prodMk (measurable_const.prodMk (continuous_eval_const (1:unitInterval)).measurable)
  change (∫ z,B z ∂((crossoverFreeCholeskyShearFiber (k+1) zero_lt_one w).map F : Measure Z[k+1])) = 0
  rw [ProbabilityMeasure.toMeasure_map,integral_map hF.aemeasurable hB.aestronglyMeasurable]
  exact integral_crossoverFreeCholeskyShearFiber_endpoint (k+1) w d

set_option maxHeartbeats 1500000 in
private theorem integral_normalized_endpoint_shear (v : ℕ → ℝ) (T : ℝ) (k : ℕ)
    (d : FlagLowerEntry (k+1) ⊕ FlagLowerEntry (k+1))
    (hI : Integrable (fun p : Z[k] ↦ crossoverCholeskyEulerCoordinates k p.2 (.inr d))
      (crossoverFreeCholeskyTangentCoordinates v k T)) :
    (∫ p : Z[k], crossoverCholeskyEulerCoordinates k p.2 (.inr d)
      ∂(crossoverFreeCholeskyTangentCoordinates v k T : Measure Z[k])) = 0 := by
  induction k with
  | zero =>
    have hbad (p : FlagLowerEntry 1) : False := by
      have h : p.1.val < p.2.val.val := p.2.property
      have hp : p.2.val.val < 1 := p.2.val.isLt
      omega
    exact (d.elim hbad hbad).elim
  | succ k ih =>
    let e := crossoverFrameComponentSplit (k+1)
    let μ := (crossoverFreeCholeskyTangentCoordinates v (k+1) T : Measure Z[k+1])
    let ν := (crossoverFreeCholeskyTangentCoordinates v k T : Measure Z[k])
    obtain ⟨d',hd⟩ := e.symm.surjective (Sum.inr d)
    have h (p : Z[k+1]) := crossoverCholeskyEulerCoordinates_succ k p.2 d'
    dsimp only [e] at hd
    simp only [hd] at h
    rcases d' with (i | j) | (i | j)
    · have hi : (crossoverFrameComponentSplit (k+1)).symm (.inl (.inl i)) = .inl i.castSucc :=
        (crossoverFrameComponentSplit (k+1)).symm_apply_eq.mpr (by simp)
      rw [hi] at hd
      cases hd
    · let f (p : Y[k]) := crossoverCholeskyEulerCoordinates k p (.inr j)
      let A (p : Z[k+1]) := p.2.1
      have hf : Continuous f := (EuclideanSpace.proj _).continuous.comp (continuous_crossoverCholeskyEulerCoordinates k)
      have hA : Measurable A := measurable_fst.comp measurable_snd
      have hmap := map_normalized_endpoint_leading v k T
      change μ.map A = ν.map Prod.snd at hmap
      have hEq : (fun p : Z[k+1] ↦ crossoverCholeskyEulerCoordinates (k+1) p.2 (.inr d)) =
          fun p ↦ f (A p) := funext h
      rw [hEq] at hI ⊢
      have hI' : Integrable f (μ.map A) :=
        (integrable_map_measure hf.aestronglyMeasurable hA.aemeasurable).mpr hI
      rw [hmap] at hI'
      have hJ := (integrable_map_measure hf.aestronglyMeasurable measurable_snd.aemeasurable).mp hI'
      have hInt := integral_map (μ := μ) hA.aemeasurable hf.aestronglyMeasurable
      rw [← hInt,hmap,
        integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
      exact ih j hJ
    · have hi : i = 0 := Subsingleton.elim _ _
      subst i
      have hj : (crossoverFrameComponentSplit (k+1)).symm (.inr (.inl 0)) = .inl (Fin.last (k+1)) :=
        (crossoverFrameComponentSplit (k+1)).symm_apply_eq.mpr (by simp)
      rw [hj] at hd
      cases hd
    · have hEq : (fun p : Z[k+1] ↦ crossoverCholeskyEulerCoordinates (k+1) p.2 (.inr d)) =
          fun p ↦ Real.sqrt 2 * p.2.2.2 j := funext h
      rw [hEq] at hI ⊢
      have hJ : Integrable (fun p : Z[k+1] ↦ p.2.2.2 j) μ := by
        have he := hI.const_mul (Real.sqrt 2)⁻¹
        refine he.congr (ae_of_all _ fun p ↦ ?_)
        change (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * p.2.2.2 j) = p.2.2.2 j
        rw [← mul_assoc,inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)),one_mul]
      rw [integral_const_mul,integral_normalized_endpoint_last_shear v k T j hJ,mul_zero]

theorem integral_crossoverFreeWeylNormalizedEulerCoordinateLaw_shear (T : ℝ) (k : ℕ)
    (d : FlagLowerEntry (k+1) ⊕ FlagLowerEntry (k+1))
    (hI : Integrable (fun p : E[k+1] ↦ p (.inr d)) (crossoverFreeWeylNormalizedEulerCoordinateLaw T k)) :
    (∫ p : E[k+1], p (.inr d) ∂(crossoverFreeWeylNormalizedEulerCoordinateLaw T k : Measure E[k+1])) = 0 := by
  let v (i : ℕ) := ((k : ℝ) - 2 * i) / 4
  let μ := (crossoverFreeCholeskyTangentCoordinates v k T : Measure Z[k])
  let W (p : Z[k]) := crossoverCholeskyEulerCoordinates k p.2
  let B (u : E[k+1]) := u (.inr d)
  have hW : Measurable W := (measurable_crossoverCholeskyEulerCoordinates k).comp measurable_snd
  have hB : Continuous B := (EuclideanSpace.proj (Sum.inr d : K[k+1])).continuous
  have hμ : (crossoverFreeWeylNormalizedEulerCoordinateLaw T k : Measure E[k+1]) = μ.map W := by
    simp only [crossoverFreeWeylNormalizedEulerCoordinateLaw,ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (measurable_crossoverCholeskyEulerCoordinates k) measurable_snd]
    rfl
  change Integrable B _ at hI
  rw [hμ] at hI
  have hI' := (integrable_map_measure hB.aestronglyMeasurable hW.aemeasurable).mp hI
  change (∫ u,B u ∂(crossoverFreeWeylNormalizedEulerCoordinateLaw T k : Measure E[k+1])) = 0
  rw [hμ,integral_map hW.aemeasurable hB.aestronglyMeasurable]
  exact integral_normalized_endpoint_shear v T k d hI'

theorem integral_crossoverFreeWeylEulerCoordinateLaw_shear (T : ℝ) (k : ℕ)
    (d : FlagLowerEntry (k+1) ⊕ FlagLowerEntry (k+1))
    (hI : Integrable (fun p : E[k+1] ↦ p (.inr d)) (crossoverFreeWeylNormalizedEulerCoordinateLaw T k)) :
    (∫ p : E[k+1], p (.inr d) ∂(crossoverFreeWeylEulerCoordinateLaw T k : Measure E[k+1])) = 0 := by
  let μ := (crossoverFreeWeylNormalizedEulerCoordinateLaw T k : Measure E[k+1])
  let A : E[k+1] →L[ℝ] E[k+1] := Real.sqrt T • ContinuousLinearMap.id ℝ E[k+1]
  let B : E[k+1] →L[ℝ] ℝ := EuclideanSpace.proj (.inr d)
  rw [crossoverFreeWeylEulerCoordinateLaw_eq_scaled,ProbabilityMeasure.toMeasure_map]
  change (∫ p,B p ∂μ.map A) = 0
  rw [integral_map A.continuous.measurable.aemeasurable B.continuous.aestronglyMeasurable]
  change (∫ p : E[k+1], Real.sqrt T * p (.inr d) ∂μ) = 0
  rw [integral_const_mul,integral_crossoverFreeWeylNormalizedEulerCoordinateLaw_shear T k d hI,mul_zero]

theorem tendsto_crossoverFreeWeylEulerCoordinateLaw_shear_mean (k : ℕ)
    (d : FlagLowerEntry (k+1) ⊕ FlagLowerEntry (k+1))
    (hI : ∀ᶠ T in 𝓝[>] (0 : ℝ),
      Integrable (fun p : E[k+1] ↦ p (.inr d)) (crossoverFreeWeylNormalizedEulerCoordinateLaw T k)) :
    Tendsto (fun T ↦ (∫ p : E[k+1], p (.inr d) ∂(crossoverFreeWeylEulerCoordinateLaw T k : Measure E[k+1])) / T)
      (𝓝[>] (0 : ℝ)) (𝓝 (crossoverCholeskyEulerDrift (k+1) (.inr d))) := by
  have h0 : crossoverCholeskyEulerDrift (k+1) (.inr d) = 0 := by
    change (0:ℝ) / 2 = 0
    simp
  rw [h0]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hI] with T ht
  rw [integral_crossoverFreeWeylEulerCoordinateLaw_shear T k d ht,zero_div]

end NHBandPoisson
