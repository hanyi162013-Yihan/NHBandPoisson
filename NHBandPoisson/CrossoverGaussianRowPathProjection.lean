module

public import NHBandPoisson.CrossoverMatrixShearTerminalProjection
public import NHBandPoisson.GaussianMatrixReadout

/-! For Gaussian drivers the path projection agrees exactly with the
finite-dimensional terminal regression on the underlying increments. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

local notation "E[" i "]" => EuclideanSpace ℝ i
local notation "P[" i "]" => C(unitInterval,E[i])
local notation "R" => Matrix J I ℝ

theorem continuous_gaussianMatrixReadout_joint :
    Continuous (fun p : R×E[I] ↦ gaussianMatrixReadout p.1 p.2) := by
  change Continuous (fun p : R×E[I] ↦ WithLp.toLp 2 (p.1 *ᵥ p.2.ofLp))
  apply (PiLp.continuous_toLp 2 (fun _ : J ↦ ℝ)).comp
  apply continuous_pi
  intro j
  simp only [Matrix.mulVec,dotProduct]
  apply continuous_finsetSum
  intro i _
  have h₁ : Continuous (fun p : R×E[I] ↦ p.1 j) := (continuous_apply j).comp continuous_fst
  have h₂ : Continuous (fun p : R×E[I] ↦ p.1 j i) := (continuous_apply i).comp h₁
  exact h₂.mul ((PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).comp continuous_snd)

set_option maxHeartbeats 4900000 in
def crossoverGaussianRowDriverPath (A : C(unitInterval,R)) : E[I] →L[ℝ] P[J] :=
  ({ toFun := fun x ↦ ⟨fun t ↦ gaussianMatrixReadout (A t) x,
        (continuous_gaussianMatrixReadout_joint (I:=I) (J:=J)).comp
          (A.continuous.prodMk continuous_const)⟩
     map_add' := by
       intro x y
       apply ContinuousMap.ext
       intro t
       exact map_add (gaussianMatrixReadout (A t)) x y
     map_smul' := by
       intro c x
       apply ContinuousMap.ext
       intro t
       exact map_smul (gaussianMatrixReadout (A t)) c x } : E[I] →ₗ[ℝ] P[J]).toContinuousLinearMap

theorem crossoverGaussianRowDriverPath_apply (A : C(unitInterval,R)) (x : E[I]) (t : unitInterval) :
    crossoverGaussianRowDriverPath A x t=gaussianMatrixReadout (A t) x := rfl

def crossoverGaussianRowDriverLaw (A : C(unitInterval,R)) (S : Matrix I I ℝ) :
    ProbabilityMeasure P[J] :=
  observationLaw (multivariateGaussian (0:E[I]) S) (crossoverGaussianRowDriverPath A).continuous.measurable

theorem crossoverMatrixRowEndpointCrossMoment_apply (μ : ProbabilityMeasure P[J])
    (h₂ : Integrable (fun f : P[J] ↦ ‖f‖^2) (μ:Measure P[J])) (i j : J) (s : unitInterval) :
    crossoverMatrixRowEndpointCrossMoment μ s i j=∫ f : P[J],(f s) i*(f 1) j ∂(μ:Measure P[J]) := by
  let F := crossoverRowEndpointProduct i j
  have hI : Integrable F (μ:Measure P[J]) := h₂.mono'
    (continuous_crossoverRowEndpointProduct i j).aestronglyMeasurable
    (ae_of_all _ (norm_crossoverRowEndpointProduct_le i j))
  exact ((ContinuousMap.evalCLM ℝ s : C(unitInterval,ℝ)→L[ℝ]ℝ).integral_comp_comm hI).symm

set_option maxHeartbeats 5800000 in
theorem crossoverMatrixRowEndpointCrossMoment_gaussianDriverLaw
    (A : C(unitInterval,R)) {S : Matrix I I ℝ} (hS : S.PosSemidef) (t : unitInterval) :
    crossoverMatrixRowEndpointCrossMoment (crossoverGaussianRowDriverLaw A S) t =
      A t*S*(A 1)ᵀ := by
  let μ := multivariateGaussian (0:E[I]) S
  let P := crossoverGaussianRowDriverLaw A S
  let U := crossoverGaussianRowDriverPath A
  have hLaw : (P:Measure P[J])=μ.map U := rfl
  let _ : IsGaussian (P:Measure P[J]) := hLaw ▸ inferInstance
  have hLp : MemLp (fun f : P[J] ↦ ‖f‖) 2 (P:Measure P[J]) :=
    (IsGaussian.memLp_two_id (μ:=(P:Measure P[J]))).norm
  have h₂ : Integrable (fun f : P[J] ↦ ‖f‖^2) (P:Measure P[J]) :=
    (memLp_two_iff_integrable_sq hLp.aestronglyMeasurable).mp hLp
  ext i j
  rw [crossoverMatrixRowEndpointCrossMoment_apply P h₂ i j t,hLaw]
  have hCont : Continuous (fun f : P[J] ↦ (f t) i*(f 1) j) :=
    ((PiLp.continuous_apply 2 (fun _ : J ↦ ℝ) i).comp (continuous_eval_const t)).mul
      ((PiLp.continuous_apply 2 (fun _ : J ↦ ℝ) j).comp (continuous_eval_const (1:unitInterval)))
  rw [integral_map U.continuous.measurable.aemeasurable hCont.aestronglyMeasurable]
  let g (B : R) (i : J) : E[I] →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp (gaussianMatrixReadout B)
  have hMean (B : R) (i : J) : (∫ x,(g B i) x ∂μ)=0 := by
    rw [(g B i).integral_comp_id_comm IsGaussian.integrable_id,
      integral_id_multivariateGaussian,map_zero]
  change (∫ x,g (A t) i x*g (A 1) j x ∂μ)=(A t*S*(A 1)ᵀ) i j
  have hCov := covariance_gaussianMatrixReadout (0:E[I]) hS (A t) (A 1) i j
  unfold ProbabilityTheory.covariance at hCov
  change (∫ x,(g (A t) i x-(∫ y,g (A t) i y ∂μ))*
    (g (A 1) j x-(∫ y,g (A 1) j y ∂μ)) ∂μ)=_ at hCov
  simpa only [hMean,sub_zero] using hCov

set_option maxHeartbeats 6200000 in
theorem crossoverMatrixTerminalRegressionPath_gaussianDriver
    (A : C(unitInterval,R)) {S : Matrix I I ℝ} (hS : S.PosSemidef) (x : E[I]) :
    let Q := A 1*S*(A 1)ᵀ
    let D := (1:Matrix I I ℝ)-S*(A 1)ᵀ*Q⁻¹*A 1
    let K := crossoverMatrixRowEndpointCrossMoment (crossoverGaussianRowDriverLaw A S)
    crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient K)
      (crossoverGaussianRowDriverPath A x)=crossoverGaussianRowDriverPath A (gaussianMatrixReadout D x) := by
  intro Q D K
  ext t i
  change (gaussianMatrixReadout (A t) x) i-
      (crossoverMatrixTerminalCoefficient K t *ᵥ (gaussianMatrixReadout (A 1) x).ofLp) i =
        (gaussianMatrixReadout (A t) (gaussianMatrixReadout D x)) i
  have hK (s : unitInterval) : K s=A s*S*(A 1)ᵀ :=
    crossoverMatrixRowEndpointCrossMoment_gaussianDriverLaw A hS s
  change (A t *ᵥ x.ofLp) i-((K t*(K 1)⁻¹) *ᵥ (A 1 *ᵥ x.ofLp)) i=
    (A t *ᵥ (D *ᵥ x.ofLp)) i
  rw [hK t,hK 1]
  unfold D Q
  simp only [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.mulVec_sub,Matrix.mulVec_mulVec,
    Matrix.mul_assoc,Pi.sub_apply]

set_option maxHeartbeats 6900000 in
theorem crossoverGaussianRow_terminalProjection_pinned_independent
    (A : C(unitInterval,R)) {S : Matrix I I ℝ} (hS : S.PosSemidef)
    (hEnd : IsUnit (A 1*S*(A 1)ᵀ).det) :
    let K := crossoverMatrixRowEndpointCrossMoment (crossoverGaussianRowDriverLaw A S)
    let F (x : E[I]) := crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient K)
      (crossoverGaussianRowDriverPath A x)
    (∀ x,F x 1=0) ∧ IndepFun F (gaussianMatrixReadout (A 1)) (multivariateGaussian (0:E[I]) S) := by
  intro K F
  let B := A 1
  let Q := B*S*Bᵀ
  let D := (1:Matrix I I ℝ)-S*Bᵀ*Q⁻¹*B
  have hQ : IsUnit Q.det := hEnd
  have hPins : B*D=0 := by
    unfold D
    rw [Matrix.mul_sub,Matrix.mul_one]
    have hE : B*(S*Bᵀ*Q⁻¹*B)=(Q*Q⁻¹)*B := by unfold Q; simp only [Matrix.mul_assoc]
    rw [hE,Matrix.mul_nonsing_inv _ hQ,Matrix.one_mul,sub_self]
  have hCross : D*S*Bᵀ=0 := by
    unfold D
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul]
    have he : ((S*Bᵀ*Q⁻¹*B)*S)*Bᵀ=(S*Bᵀ)*(Q⁻¹*Q) := by
      unfold Q
      simp only [Matrix.mul_assoc]
    rw [he,Matrix.nonsing_inv_mul _ hQ,Matrix.mul_one,sub_self]
  have hF (x : E[I]) : F x=crossoverGaussianRowDriverPath A (gaussianMatrixReadout D x) :=
    crossoverMatrixTerminalRegressionPath_gaussianDriver A hS x
  constructor
  · intro x
    rw [hF x,crossoverGaussianRowDriverPath_apply]
    ext i
    change (B *ᵥ (D *ᵥ x.ofLp)) i=0
    rw [Matrix.mulVec_mulVec,hPins,Matrix.zero_mulVec]
    rfl
  · have hi := indepFun_gaussianMatrixReadout_of_cross_zero (0:E[I]) hS D B hCross
    let V : (I→ℝ)→P[J] := crossoverGaussianRowDriverPath A ∘ WithLp.toLp 2
    have hV : Measurable V := (crossoverGaussianRowDriverPath A).continuous.measurable.comp
      (MeasurableEquiv.toLp 2 (I→ℝ)).measurable
    have hB : Measurable (WithLp.toLp 2 : (J→ℝ)→E[J]) :=
      (MeasurableEquiv.toLp 2 (J→ℝ)).measurable
    have h := hi.comp hV hB
    have hEq : F=fun x ↦ crossoverGaussianRowDriverPath A (gaussianMatrixReadout D x) := funext hF
    rw [hEq]
    exact h

end NHBandPoisson
