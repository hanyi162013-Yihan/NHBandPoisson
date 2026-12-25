module

public import NHBandPoisson.CrossoverBrownianShearJointLimit
public import NHBandPoisson.CrossoverShearFiberLimit

/-! The unpinned continuum row is defined for any positive time and
continuous family of weights, with compatible joint and fiber laws. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "I[" k "]" => Fin k×Fin 2
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ I[k])
local notation "D[" k "]" => I[k]→C(unitInterval,ℝ)

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X] [Nonempty X]

private theorem crossoverBrownianShear_time_scale {T : ℝ} (hT : 0<T) :
    let τ := 4*T/3
    let W (n : ℕ) := (n+1:ℝ)/τ
    0<τ ∧ (∀ n,0<W n) ∧
      Tendsto (fun n : ℕ ↦ (n+1:ℝ)/W n) atTop (𝓝 τ) ∧
      3*(τ/2)/(2*(1-(0:ℝ)))=T := by
  intro τ W
  have hτ : 0<τ := by unfold τ; positivity
  have hEq (n : ℕ) : (n+1:ℝ)/W n=τ := by
    unfold W
    rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ (by positivity : (n+1:ℝ)≠0)]
  refine ⟨hτ,fun n ↦ div_pos (by positivity) hτ,?_,?_⟩
  · simp only [hEq,tendsto_const_nhds]
  · unfold τ
    ring

set_option maxHeartbeats 7700000 in
theorem exists_crossoverBrownianShear_fiber_limit (k : ℕ) {T : ℝ} (hT : 0<T)
    (w : X×unitInterval→M[k]) (hw : Continuous w) :
    ∃ P : X→ProbabilityMeasure V[k],Continuous P ∧
      ∀ x,Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m T (fun u ↦ w (x,u)))
        atTop (𝓝 (P x)) := by
  let τ := 4*T/3
  let W (n : ℕ) := (n+1:ℝ)/τ
  obtain ⟨hτ,hW,hRatio,hTime⟩ := crossoverBrownianShear_time_scale hT
  obtain ⟨P,hP,hMesh,_⟩ := exists_crossoverCyclicComplexShear_fiber_limit k w hw
    (fun _ ↦ 0) (q₀:=0) (δ:=1) (τ:=τ) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (fun _ ↦ le_rfl) (fun _ ↦ by norm_num) tendsto_const_nhds id tendsto_id W hW hτ.le hRatio
  refine ⟨P,hP,?_⟩
  have hTime' : 3*(τ/2)/(2*(1-(0:ℝ)))=T := hTime
  change ∀ x,Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m
    (3*(τ/2)/(2*(1-(0:ℝ)))) (fun u ↦ w (x,u))) atTop (𝓝 (P x)) at hMesh
  rwa [hTime'] at hMesh

set_option maxHeartbeats 8600000 in
theorem exists_crossoverBrownianShear_joint_coupling (k : ℕ) {T : ℝ} (hT : 0<T)
    (μ : ProbabilityMeasure X) (w : X×unitInterval→M[k]) (hw : Continuous w)
    (P : X→ProbabilityMeasure V[k])
    (hMesh : ∀ x,Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m T (fun u ↦ w (x,u)))
      atTop (𝓝 (P x))) :
    let Q := ProbabilityMeasure.pi (fun _ : I[k] ↦ crossoverBrownianFreeDriverLaw T)
    ∃ G : X×D[k]→X×V[k],Measurable G ∧
      ∀ᵐ x ∂(μ:Measure X),(Q.map (fun z ↦ G (x,z)))=(P x).map (fun f ↦ (x,f)) := by
  intro Q
  let τ := 4*T/3
  let W (n : ℕ) := (n+1:ℝ)/τ
  obtain ⟨hτ,hW,hRatio,hTime⟩ := crossoverBrownianShear_time_scale hT
  have hTime' : 3*(τ/2)/(2*(1-(0:ℝ)))=T := hTime
  have hMesh' : ∀ x,Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m
      (3*(τ/2)/(2*(1-(0:ℝ)))) (fun u ↦ w (x,u))) atTop (𝓝 (P x)) := by
    rw [hTime']
    exact hMesh
  obtain ⟨G,hG,hFib,_⟩ := exists_tendsto_crossoverCyclicComplexContinuousShearLaw_with_fibers
    k (fun _ ↦ μ) tendsto_const_nhds w hw
    (fun _ ↦ 0) (q₀:=0) (δ:=1) (τ:=τ) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (fun _ ↦ le_rfl) (fun _ ↦ by norm_num) tendsto_const_nhds id tendsto_id W hW hτ.le hRatio P hMesh'
  refine ⟨G,hG,?_⟩
  change ∀ᵐ x ∂(μ:Measure X),
    ((ProbabilityMeasure.pi (fun _ : I[k] ↦ crossoverBrownianFreeDriverLaw
      (3*(τ/2)/(2*(1-(0:ℝ)))))).map (fun z ↦ G (x,z)))=(P x).map (fun f ↦ (x,f)) at hFib
  rwa [hTime'] at hFib

end NHBandPoisson
