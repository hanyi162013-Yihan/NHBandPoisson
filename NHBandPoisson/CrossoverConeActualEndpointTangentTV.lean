module

public import NHBandPoisson.CrossoverConeShearTangentTV
public import NHBandPoisson.CrossoverConeActualEulerGaussianTangent
public import NHBandPoisson.GaussianTraceTranslationVariation
public import NHBandPoisson.CriticalRingEigenlineCoordinateLimit

/-! The normalized actual Cholesky terminal coordinates converge in total
variation to their independent diagonal and shear Gaussian tangent. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × C(unitInterval,Fin k → Fin k → ℂ)
local notation "R[" k "]" => EuclideanSpace ℝ (Fin k × Fin 2)
local notation "V[" k "]" => C(unitInterval,R[k])
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k
local notation "Z[" k "]" => X[k+1] × Y[k]
local notation "I[" k "]" => ℝ × (Z[k] × P)
local notation "W[" k "]" => X[k] × P

private def crossoverConeTerminalEndpointLaw (v : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    Measure Y[k] :=
  (crossoverFreeCholeskyTangentCoordinates v k t : Measure Z[k]).map Prod.snd

private def crossoverConeNormalizedDiagonalEndpointLaw (v t : ℝ) : Measure ℝ :=
  (crossoverCholeskyNormalizedDiagonalFamily v t : Measure P).map (fun b ↦ b 1)

private instance (v : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    IsProbabilityMeasure (crossoverConeTerminalEndpointLaw v k t) :=
  (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance

private instance (v t : ℝ) :
    IsProbabilityMeasure (crossoverConeNormalizedDiagonalEndpointLaw v t) :=
  (Measure.isProbabilityMeasure_map_iff
    ((continuous_eval_const (1:unitInterval)).measurable.aemeasurable)).mpr inferInstance

private theorem crossoverConeNormalizedDiagonalEndpointLaw_eq (v t : ℝ) :
    crossoverConeNormalizedDiagonalEndpointLaw v t =
      gaussianReal (Real.sqrt t*v) (1/4) := by
  have hD : crossoverCholeskyNormalizedDiagonalFamily v t =
      crossoverCholeskyDiagonalFreePathLaw 1 (Real.sqrt t*v) := by
    unfold crossoverCholeskyNormalizedDiagonalFamily crossoverCholeskyDiagonalFreePathLaw
    rw [one_mul]
  unfold crossoverConeNormalizedDiagonalEndpointLaw
  rw [hD]
  have h := congrArg (Measure.map Prod.snd)
    (map_crossoverCholeskyDiagonalFreePathLaw_bridge_endpoint (by norm_num : (0:ℝ) ≤ 1) (Real.sqrt t*v))
  simp only [Measure.map_map measurable_snd
    (continuous_unitIntervalBridge.measurable.prodMk (continuous_eval_const (1:unitInterval)).measurable),
    Function.comp_def,Measure.map_snd_prod,measure_univ,one_smul] at h
  rw [h]
  change gaussianReal (1 * (Real.sqrt t*v)) (1/4:ℝ).toNNReal = _
  rw [one_mul,show (1/4:ℝ).toNNReal = (1/4:ℝ≥0) by
    apply NNReal.coe_injective
    norm_num]

private theorem tendsto_tvDist_crossoverConeNormalizedDiagonalEndpointLaw (v : ℝ) :
    Tendsto (fun t ↦ tvDist (crossoverConeNormalizedDiagonalEndpointLaw v t)
      (crossoverCholeskyDiagonalEndpointLaw 1 0 : Measure ℝ)) (𝓝 (0:ℝ)) (𝓝 0) := by
  have h₀ : (crossoverCholeskyDiagonalEndpointLaw 1 0 : Measure ℝ) = gaussianReal 0 (1/4) := by
    change gaussianReal (1 * 0) (1/4:ℝ).toNNReal = _
    rw [mul_zero,show (1/4:ℝ).toNNReal = (1/4:ℝ≥0) by
      apply NNReal.coe_injective
      norm_num]
  simp_rw [crossoverConeNormalizedDiagonalEndpointLaw_eq,h₀]
  have hB : Tendsto (fun t : ℝ ↦ Real.sqrt (Real.exp ((Real.sqrt t*v)^2/(1/4:ℝ))-1))
      (𝓝 (0:ℝ)) (𝓝 0) := by
    have hC : Continuous (fun t : ℝ ↦ Real.sqrt (Real.exp ((Real.sqrt t*v)^2/(1/4:ℝ))-1)) :=
      Real.continuous_sqrt.comp ((Real.continuous_exp.comp
        (((Real.continuous_sqrt.mul_const v).pow 2).div_const _ )).sub continuous_const)
    simpa using hC.tendsto (0:ℝ)
  exact squeeze_zero (fun _ ↦ tvDist_nonneg)
    (fun t ↦ by
      have h := tvDist_gaussianReal_mean_le (show (0:ℝ≥0) < 1/4 by norm_num) (Real.sqrt t*v)
      simpa using h) hB

set_option maxHeartbeats 3600000 in
private theorem tendsto_tvDist_crossoverConeTerminalEndpointLaw (v : ℕ → ℝ) (k : ℕ) :
    Tendsto (fun t ↦ tvDist (crossoverConeTerminalEndpointLaw v k t)
      (crossoverCholeskyFlatTerminalTangentLaw k : Measure Y[k])) (𝓝 (0:ℝ)) (𝓝 0) := by
  induction k with
  | zero =>
    have h (t : ℝ) : crossoverConeTerminalEndpointLaw v 0 t =
        crossoverConeNormalizedDiagonalEndpointLaw (v 0) t := by
      unfold crossoverConeTerminalEndpointLaw crossoverFreeCholeskyTangentCoordinates
      have hM : Measurable (fun b : P ↦ ((crossoverRankOneLogVector (Real.sqrt t • b),
          crossoverRankOnePositivePath (Real.sqrt t • b)),b 1)) :=
        (((continuous_crossoverRankOneLogVector.prodMk continuous_crossoverRankOnePositivePath).comp
        (continuous_id.const_smul (Real.sqrt t))).prodMk (continuous_eval_const 1)).measurable
      rw [ProbabilityMeasure.toMeasure_map,Measure.map_map measurable_snd hM]
      rfl
    simp_rw [h,crossoverCholeskyFlatTerminalTangentLaw]
    exact tendsto_tvDist_crossoverConeNormalizedDiagonalEndpointLaw (v 0)
  | succ k ih =>
    let Q (t : ℝ) := crossoverFreeCholeskyTangentCoordinates v k t
    let D (t : ℝ) := crossoverCholeskyNormalizedDiagonalFamily (v (k+1)) t
    let A (t : ℝ) : ProbabilityMeasure I[k] := (diracProba t).prod ((Q t).prod (D t))
    let g (p : I[k]) : W[k+1] := (p.2.1.1,Real.sqrt p.1 • p.2.2)
    let x₀ : W[k+1] := (crossoverCholeskyIdentityPath (k+1),0)
    let K := crossoverConeShearEndpointKernel (k+1)
    let L := K x₀
    let F (p : I[k] × R[k+1]) : Y[k+1] := (p.1.2.1.2,(p.1.2.2 1,p.2))
    have hg : Continuous g := continuous_snd.fst.fst.prodMk
      ((Real.continuous_sqrt.comp continuous_fst).smul continuous_snd.snd)
    have hF : Measurable F := measurable_fst.snd.fst.snd.prodMk
      (((continuous_eval_const (1:unitInterval)).measurable.comp measurable_fst.snd.snd).prodMk measurable_snd)
    have hA : Continuous A := ProbabilityMeasure.continuous_prod.comp (continuous_diracProba.prodMk
      (ProbabilityMeasure.continuous_prod.comp
        ((continuous_crossoverFreeCholeskyTangentCoordinates v k).prodMk
          (continuous_crossoverCholeskyNormalizedDiagonalFamily (v (k+1))))))
    have hA₀ : (A 0).map g = diracProba x₀ := by
      apply ProbabilityMeasure.toMeasure_injective
      have hDir : Set.EqOn g (fun _ ↦ x₀) {p : I[k] | p.1 = 0 ∧ p.2.1.1 = crossoverCholeskyIdentityPath (k+1)} := by
        intro p hp
        change (p.2.1.1,Real.sqrt p.1 • p.2.2) = (crossoverCholeskyIdentityPath (k+1),0)
        rw [hp.1,hp.2,Real.sqrt_zero,zero_smul]
      have hAe : ∀ᵐ p ∂(A 0 : Measure I[k]), p.1 = 0 ∧ p.2.1.1 = crossoverCholeskyIdentityPath (k+1) := by
        unfold A Q
        rw [crossoverFreeCholeskyTangentCoordinates_zero]
        simp only [ProbabilityMeasure.toMeasure_prod]
        change ∀ᵐ p ∂(Measure.dirac (0:ℝ)).prod
          (((Measure.dirac (crossoverCholeskyIdentityPath (k+1))).prod
            (crossoverCholeskyFlatTerminalTangentLaw k : Measure Y[k])).prod (D 0 : Measure P)),
          p.1 = 0 ∧ p.2.1.1 = crossoverCholeskyIdentityPath (k+1)
        exact (Measure.ae_prod_iff_ae_ae
          ((measurableSet_eq_fun measurable_fst measurable_const).inter
            (measurableSet_eq_fun measurable_snd.fst.fst measurable_const))).mpr (by
          rw [ae_dirac_eq]
          change ∀ᵐ (p : Z[k] × P) ∂_, (0:ℝ) = 0 ∧ p.1.1 = crossoverCholeskyIdentityPath (k+1)
          simp only [true_and]
          apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst.fst measurable_const)).mpr
          have hInner : ∀ᵐ p : Z[k] ∂(Measure.dirac (crossoverCholeskyIdentityPath (k+1))).prod
              (crossoverCholeskyFlatTerminalTangentLaw k : Measure Y[k]), p.1 = crossoverCholeskyIdentityPath (k+1) := by
            apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_const)).mpr
            rw [ae_dirac_eq]
            exact ae_of_all _ fun _ ↦ rfl
          exact hInner.mono fun _ hp ↦ ae_of_all _ fun _ ↦ hp)
      rw [ProbabilityMeasure.toMeasure_map,Measure.map_congr (hAe.mono hDir)]
      rw [Measure.map_const,measure_univ,one_smul]
      rfl
    have hG := ((ProbabilityMeasure.continuous_map hg).comp hA).tendsto (0:ℝ)
    change Tendsto (fun t ↦ (A t).map g) (𝓝 (0:ℝ)) (𝓝 ((A 0).map g)) at hG
    rw [hA₀] at hG
    have hTV := tendsto_tvDist_compProd_comap_const_of_tendsto_dirac g hg.measurable hG K
      (tendsto_tvDist_crossoverConeShearEndpointKernel (k+1) (Nat.succ_pos _) x₀)
    have hActual (t : ℝ) : crossoverConeTerminalEndpointLaw v (k+1) t =
        (((A t : Measure I[k]) ⊗ₘ K.comap g hg.measurable)).map F := by
      let J := probabilityMeasureKernelOfContinuous _ (continuous_crossoverFreeCholeskyTangentCoordinateStep k)
      let G := probabilityMeasureKernelOfContinuous _ (continuous_crossoverFreeCholeskyShearFiber (k+1) zero_lt_one)
      apply Measure.ext
      intro S hS
      change ((A t : Measure I[k]).bind J).map Prod.snd S = _
      rw [Measure.map_apply measurable_snd hS,Measure.bind_apply (measurable_snd hS) J.measurable.aemeasurable,
        Measure.map_apply hF hS,Measure.compProd_apply (hF hS)]
      apply lintegral_congr
      intro p
      let H (z : V[k+1]) :=
        (crossoverQuadraticStateExtend (k+1) (g p,Real.sqrt p.1 • z),(p.2.1.2,(p.2.2 1,z 1)))
      have hH : Measurable H :=
        (((continuous_crossoverQuadraticStateExtend (k+1)).comp
          (continuous_const.prodMk (continuous_id.const_smul (Real.sqrt p.1)))).prodMk
            (continuous_const.prodMk (continuous_const.prodMk (continuous_eval_const 1)))).measurable
      have hEval : Measurable (fun z : V[k+1] ↦ z 1) := (continuous_eval_const (1:unitInterval)).measurable
      change ((G (g p)).map H) (Prod.snd ⁻¹' S) =
        (K (g p)) (Prod.mk p ⁻¹' (F ⁻¹' S))
      rw [Measure.map_apply hH (measurable_snd hS)]
      unfold K crossoverConeShearEndpointKernel
      have hMk : Measurable (Prod.mk p : R[k+1] → I[k] × R[k+1]) := measurable_prodMk_left
      have hSec : MeasurableSet (Prod.mk p ⁻¹' (F ⁻¹' S)) := hMk (hF hS)
      rw [Kernel.map_apply _ hEval, Measure.map_apply hEval hSec]
      rfl
    have hFrozen (t : ℝ) : (((A t : Measure I[k]) ⊗ₘ Kernel.const I[k] L)).map F =
        (crossoverConeTerminalEndpointLaw v k t).prod
          ((crossoverConeNormalizedDiagonalEndpointLaw (v (k+1)) t).prod L) := by
      let B (p : I[k]) : Y[k] × ℝ := (p.2.1.2,p.2.2 1)
      let C (q : (Y[k] × ℝ) × R[k+1]) : Y[k+1] := (q.1.1,(q.1.2,q.2))
      have hB : Measurable B := measurable_snd.fst.snd.prodMk
        ((continuous_eval_const (1:unitInterval)).measurable.comp measurable_snd.snd)
      have hC : Measurable C := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
      rw [Measure.compProd_const]
      change (((A t : Measure I[k]).prod L).map (C ∘ Prod.map B id)) = _
      rw [← Measure.map_map hC (hB.prodMap measurable_id),← Measure.map_prod_map _ _ hB measurable_id,Measure.map_id]
      have hAB : (A t : Measure I[k]).map B =
          (crossoverConeTerminalEndpointLaw v k t).prod
            (crossoverConeNormalizedDiagonalEndpointLaw (v (k+1)) t) := by
        unfold A B
        simp only [ProbabilityMeasure.toMeasure_prod]
        change Measure.map ((Prod.map Prod.snd (fun b : P ↦ b 1)) ∘ Prod.snd) _ = _
        rw [← Measure.map_map (measurable_snd.prodMap (continuous_eval_const (1:unitInterval)).measurable)
          measurable_snd,Measure.map_snd_prod,measure_univ,one_smul,
          ← Measure.map_prod_map _ _ measurable_snd (continuous_eval_const (1:unitInterval)).measurable]
        rfl
      rw [hAB]
      exact (measurePreserving_prodAssoc _ _ _).map_eq
    have hL : L = (zeroMeanMultivariateGaussianLaw
        ((1/2:ℝ) • (1 : Matrix (Fin (k+1) × Fin 2) (Fin (k+1) × Fin 2) ℝ)) : Measure R[k+1]) :=
      crossoverConeShearEndpointKernel_identity (k+1)
    have : IsProbabilityMeasure L := by rw [hL]; infer_instance
    have hDiag := tendsto_tvDist_crossoverConeNormalizedDiagonalEndpointLaw (v (k+1))
    have hBound := (hTV.add (ih.add hDiag))
    simp only [add_zero] at hBound
    apply squeeze_zero (fun _ ↦ tvDist_nonneg) _ hBound
    intro t
    have hinj := tvDist_map_le_of_measurable
      ((A t : Measure I[k]) ⊗ₘ K.comap g hg.measurable)
      ((A t : Measure I[k]) ⊗ₘ Kernel.const I[k] L) hF
    rw [← hActual,hFrozen] at hinj
    let μ := crossoverConeTerminalEndpointLaw v k t
    let ν := crossoverConeNormalizedDiagonalEndpointLaw (v (k+1)) t
    let μ₀ := (crossoverCholeskyFlatTerminalTangentLaw k : Measure Y[k])
    let ν₀ := (crossoverCholeskyDiagonalEndpointLaw 1 0 : Measure ℝ)
    have hProd : tvDist (μ.prod (ν.prod L)) (μ₀.prod (ν₀.prod L)) ≤ tvDist μ μ₀ + tvDist ν ν₀ := by
      have h := tvDist_triangle (μ.prod (ν.prod L)) (μ₀.prod (ν.prod L)) (μ₀.prod (ν₀.prod L))
      rwa [tvDist_prod_right_eq_of_probability,tvDist_prod_left_eq_of_probability,
        tvDist_prod_right_eq_of_probability] at h
    rw [crossoverCholeskyFlatTerminalTangentLaw,ProbabilityMeasure.toMeasure_prod,ProbabilityMeasure.toMeasure_prod,
      ← hL]
    exact (tvDist_triangle _ (μ.prod (ν.prod L)) _).trans (add_le_add hinj hProd)

theorem tendsto_tvDist_crossoverFreeWeylNormalizedEulerCoordinateLaw (k : ℕ) :
    Tendsto (fun t ↦ tvDist (crossoverFreeWeylNormalizedEulerCoordinateLaw t k :
      Measure (EuclideanSpace ℝ (GinibreHermitianComponent (k+1))))
      (stdGaussian (EuclideanSpace ℝ (GinibreHermitianComponent (k+1)))))
      (𝓝 (0:ℝ)) (𝓝 0) := by
  let v (i : ℕ) := ((k:ℝ)-2*i)/4
  have hTV := tendsto_tvDist_crossoverConeTerminalEndpointLaw v k
  have hE : Measurable (crossoverCholeskyEulerCoordinates k) :=
    measurable_crossoverCholeskyEulerCoordinates k
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun t ↦ ?_) hTV
  have h₀ : crossoverConeTerminalEndpointLaw v k 0 =
      (crossoverCholeskyFlatTerminalTangentLaw k : Measure Y[k]) := by
    unfold crossoverConeTerminalEndpointLaw
    rw [crossoverFreeCholeskyTangentCoordinates_zero]
    simp only [ProbabilityMeasure.toMeasure_prod,Measure.map_snd_prod,measure_univ,one_smul]
  rw [← crossoverFreeWeylNormalizedEulerCoordinateLaw_zero k]
  simp only [crossoverFreeWeylNormalizedEulerCoordinateLaw,ProbabilityMeasure.toMeasure_map]
  change tvDist ((crossoverConeTerminalEndpointLaw v k t).map _)
    ((crossoverConeTerminalEndpointLaw v k 0).map _) ≤ _
  rw [h₀]
  exact tvDist_map_le_of_measurable _ _ hE

end NHBandPoisson
